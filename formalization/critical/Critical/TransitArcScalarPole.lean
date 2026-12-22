import Critical.TransitArcScalarMomentum
import Critical.TransitArcScalarDaughters

noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology Function
open scoped FixedMass InnerProductSpace ComplexConjugate Classical
set_option maxHeartbeats 480000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}
variable {ι : Type} {A : ι → Ω → ℝ} {U : ι → ℝ → Random Ω}
    {F : ι → I → Random Ω}


namespace Ordered


variable {D : Type} [MeasurableSpace D] {r : Action μ D} {V : Channels Ω}

def put (p : ι → I) (l : I) (S : Finset ι) : Option S → I :=
  fun j => j.elim l (fun i => p i.1)

def more (p : ι → I) (l m : I) (S : Finset ι) : Option (Option S) → I :=
  fun j => j.elim l (put p m S)

theorem put_sum (p : ι → I) (l : I) (S : Finset ι) :
    (∑ i, put p l S i) = l + ∑ i ∈ S, p i := by
  rw [Fintype.sum_option, ← Finset.sum_attach S p]
  rfl

theorem single_support (h : ∀ i j, r.Frequency i j (V i j).value)
    {p q : ι → I} {l m : I} {S : Finset ι}
    (hne : raw μ (one (fun j => V (p j) (q j)) (V l m) S) ≠ 0) :
    l + ∑ i ∈ S, p i = m + ∑ i ∈ S, q i := by
  rw [← put_sum,← put_sum]
  refine momentum (r:=r) ?_ hne
  intro i
  cases i with
  | none => exact h l m
  | some i => exact h (p i.1) (q i.1)

def pole (p q : ι → I) (l : I) (S : Finset ι) :=
  (l + ∑ i ∈ S, p i) - ∑ i ∈ S, q i

theorem support_left (h : ∀ i j, r.Frequency i j (V i j).value)
    {p q : ι → I} {l k : I} {S : Finset ι} (hk : k ≠ pole p q l S) :
    raw μ (one (fun j => V (p j) (q j)) (V l k) S) = 0 := by
  by_contra hn
  exact hk (eq_sub_iff_add_eq.mpr (single_support h hn).symm)

theorem support_right (h : ∀ i j, r.Frequency i j (V i j).value)
    {p q : ι → I} {m k : I} {S : Finset ι} (hk : k ≠ pole q p m S) :
    raw μ (one (fun j => V (p j) (q j)) (V k m) S) = 0 := by
  by_contra hn
  exact hk (eq_sub_iff_add_eq.mpr (single_support h hn))

end Ordered
end Critical.Tangent.Cubic
