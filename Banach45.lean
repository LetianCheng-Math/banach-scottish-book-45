import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Topology.Instances.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Abel

/-!
# A four-factor counterexample to Banach's Scottish Book Problem 45

The discrete group in this file is the full permutation group on a space of
registers. The paper uses a smaller subgroup to obtain additional properties.
-/

open Filter Topology

namespace Banach45

abbrev Bit := ZMod 2
abbrev X := ℕ → Multiplicative Bit
abbrev State := (X → Bit) × Bit
abbrev D := Equiv.Perm State
abbrev G := X × D

def shift (x : X) : D where
  toFun p := (fun t => p.1 (x * t), p.2)
  invFun p := (fun t => p.1 (x⁻¹ * t), p.2)
  left_inv p := by simp
  right_inv p := by simp

def T : X →* D where
  toFun := shift
  map_one' := by ext p <;> simp [shift]
  map_mul' x y := by
    apply Equiv.Perm.ext
    rintro ⟨v, b⟩
    simp [shift, ← mul_assoc, mul_comm y x]

def A (f : X → Bit) : D where
  toFun p := (p.1 + f, p.2)
  invFun p := (p.1 - f, p.2)
  left_inv p := by simp
  right_inv p := by simp

def B : D where
  toFun p := (p.1, p.2 + p.1 1)
  invFun p := (p.1, p.2 - p.1 1)
  left_inv p := by simp
  right_inv p := by simp

def Z (i : Bit) : D where
  toFun p := (p.1, p.2 + i)
  invFun p := (p.1, p.2 - i)
  left_inv p := by simp
  right_inv p := by simp

theorem shift_A (x : X) (f : X → Bit) :
    T x * A f * (T x)⁻¹ = A (fun t => f (x * t)) := by
  rw [← map_inv]
  apply Equiv.Perm.ext
  rintro ⟨v,b⟩
  simp [T, shift, A]
  rfl

theorem read_bit (f : X → Bit) : B * A f * B⁻¹ * (A f)⁻¹ = Z (f 1) := by
  apply Equiv.Perm.ext
  rintro ⟨v,b⟩
  change ((v - f) + f, b - (v - f) 1 + (v - f + f) 1) = (v, b + f 1)
  simp only [sub_add_cancel, Pi.sub_apply, Prod.mk.injEq, true_and]
  abel

theorem Z_zero : Z 0 = 1 := by
  apply Equiv.Perm.ext
  rintro ⟨v,b⟩
  change (v, b + 0) = (v,b)
  simp

theorem Z_ne : Z 1 ≠ 1 := by
  intro h
  have e := congrArg (fun k : D => (k (0,0)).2) h
  change (0 : Bit) + 1 = 0 at e
  exact one_ne_zero ((zero_add _).symm.trans e)

def pos (d : D) : G →* G :=
  (MonoidHom.inr X D).comp ((MulAut.conj d).toMonoidHom.comp
    (T.comp (MonoidHom.fst X D)))

def neg (d : D) : G →* G :=
  (MonoidHom.inr X D).comp ((MulAut.conj d).toMonoidHom.comp
    (T.comp (invMonoidHom.comp (MonoidHom.fst X D))))

/-- The second coordinate can record any bit function vanishing at the identity. -/
theorem encode (f : X → Bit) (h : f 1 = 0) :
    ∃ U V W Y : G →* G, ∀ g, U g * V g * W g * Y g = (1, Z (f g.1)) := by
  refine ⟨pos B, neg (B * A f), pos (B * A f * B⁻¹), neg 1, ?_⟩
  rintro ⟨x,d⟩
  have idc := (read_bit f).trans ((congrArg Z h).trans Z_zero)
  apply Prod.ext
  · change (1 : X) * 1 * 1 * 1 = 1
    simp
  change MulAut.conj B (T x) * MulAut.conj (B * A f) (T (x⁻¹)) *
    MulAut.conj (B * A f * B⁻¹) (T x) * MulAut.conj (1 : D) (T (x⁻¹)) = Z (f x)
  simp only [MulAut.conj_apply, map_inv]
  have cut : (B * A f * B⁻¹)⁻¹ = (A f)⁻¹ :=
    congrArg Inv.inv (mul_inv_eq_one.mp idc)
  rw [cut]
  calc
    _ = B * (T x * A f * (T x)⁻¹) * B⁻¹ * (T x * A f * (T x)⁻¹)⁻¹ := by group
    _ = Z (f x) := by rw [shift_A, read_bit, mul_one]

local instance : TopologicalSpace D := ⊥
local instance : DiscreteTopology D := ⟨rfl⟩

def mark : X := fun _ => Multiplicative.ofAdd (1 : Bit)

theorem mark_ne : mark ≠ 1 := by
  intro h
  exact one_ne_zero (show (1 : Bit) = 0 from congrFun h 0)

open Classical in
noncomputable def spike (x : X) : Bit := if x = mark then 1 else 0

def readPrefix (n : ℕ) (x : X) : Fin n → Multiplicative Bit := fun i => x i

open Classical in
noncomputable def approxMap (n : ℕ) (g : G) : G :=
  (1, Z (if readPrefix n g.1 = readPrefix n mark then 1 else 0))

theorem approx_continuous (n : ℕ) : Continuous (approxMap n) := by
  classical
  have hr : Continuous (readPrefix n) :=
    continuous_pi fun i => continuous_apply i.val
  exact (continuous_of_discreteTopology (f := fun y : Fin n → Multiplicative Bit =>
    ((1 : X), Z (if y = readPrefix n mark then 1 else 0)))).comp (hr.comp continuous_fst)

noncomputable def target (g : G) : G := (1, Z (spike g.1))

theorem approx_limit (g : G) : Tendsto (fun n => approxMap n g) atTop (𝓝 (target g)) := by
  classical
  apply EventuallyEq.tendsto
  by_cases h : g.1 = mark
  · exact Eventually.of_forall fun _ => by simp [approxMap, target, spike, h]
  obtain ⟨i,hi⟩ : ∃ i, g.1 i ≠ mark i := not_forall.mp (mt funext h)
  filter_upwards [eventually_gt_atTop i] with n hn
  have hp : readPrefix n g.1 ≠ readPrefix n mark := fun e => hi (congrFun e ⟨i,hn⟩)
  simp [approxMap, target, spike, h, hp]

def nearMark (n : ℕ) : X := fun i => if n = i then 1 else mark i

theorem jump : ¬ Continuous target := by
  have ht : Tendsto nearMark atTop (𝓝 mark) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply EventuallyEq.tendsto
    filter_upwards [eventually_gt_atTop i] with n hn
    exact ite_eq_right (ne_of_gt hn)
  have he : ∀ n, nearMark n ≠ mark := by
    intro n h
    have e := congrFun h n
    rw [nearMark, ite_eq_left rfl] at e
    exact zero_ne_one (show (0 : Bit) = 1 from e)
  intro hc
  have hlim := (hc.tendsto (mark, (1 : D))).comp
    (ht.prodMk_nhds (tendsto_const_nhds (x := (1 : D))))
  have hz : Tendsto (fun n => target (nearMark n, 1)) atTop (𝓝 (1 : G)) := by
    apply EventuallyEq.tendsto
    exact Eventually.of_forall fun n => by simp [target, spike, he n, Z_zero]
  have eq : target (mark,1) = 1 := tendsto_nhds_unique hlim hz
  apply Z_ne
  simpa [target, spike] using congrArg Prod.snd eq

theorem not_abelian : ∃ a b : G, a * b ≠ b * a := by
  let f : X → Bit := fun _ => 1
  refine ⟨(1,B),(1,A f),fun he => Z_ne ?_⟩
  have h : B * A f = A f * B := congrArg Prod.snd he
  calc
    Z 1 = B * A f * B⁻¹ * (A f)⁻¹ := (read_bit f).symm
    _ = 1 := by rw [h]; group

/-- A complete metric nonabelian topological group and four endomorphisms
whose product is the pointwise limit of continuous self-maps but is discontinuous. -/
theorem counterexample :
    ∃ (H : Type) (_ : Group H) (_ : MetricSpace H), IsTopologicalGroup H ∧
      CompleteSpace H ∧ (∃ a b : H, a * b ≠ b * a) ∧
      ∃ U V W Y : H →* H,
        (∃ L : ℕ → H → H, (∀ n, Continuous (L n)) ∧
          ∀ g, Tendsto (fun n => L n g) atTop (𝓝 (U g * V g * W g * Y g))) ∧
        ¬ Continuous (fun g => U g * V g * W g * Y g) := by
  have hs : spike 1 = 0 := by simp [spike, Ne.symm mark_ne]
  obtain ⟨U,V,W,Y,h⟩ := encode spike hs
  have eq : (fun g => U g * V g * W g * Y g) = target := funext h
  let := TopologicalSpace.upgradeIsCompletelyMetrizable G
  refine ⟨G, inferInstance, inferInstance, inferInstance, inferInstance, not_abelian,
    U,V,W,Y, ⟨approxMap, approx_continuous, ?_⟩, ?_⟩
  · intro g
    rw [h g]
    exact approx_limit g
  · rw [eq]
    exact jump

#print axioms counterexample

end Banach45
