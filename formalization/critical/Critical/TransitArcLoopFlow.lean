import Critical.TransitArcLoopTriangle

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)


def wheel (F : I → I → I → ℂ) (k l j : I) := F k l j + F l k j

def rotation (a : RealAxis.HeatSymbol) (t : ℝ) (F : I → I → I → ℂ) (k l : I) :=
  ∑' j, coeff a t j * wheel F k l j

/-- Two orientations of the cubic term and two boundary vertices.
The same representation applies even when k and l coincide. -/
structure Cycle (a : RealAxis.HeatSymbol) (t : ℝ) (f : ℝ → ℂ)
    (F : I → I → I → ℂ) (k l : I) (b c : ℂ) : Prop where
  series : Summable (fun j => coeff a t j * wheel F k l j)
  deriv : HasDerivAt f (rotation a t F k l + 2 * (coeff a t k*b + coeff a t l*c)) t

theorem cycle_of_trace {f : ℝ → ℂ} {G : I → ℂ} {F : I → I → I → ℂ}
    {k l : I} {b c : ℂ} (h : Trace a t f G)
    (hs : ∀ j, G j = wheel F k l j + 2*((if j = k then b else 0) +
      (if j = l then c else 0))) : Cycle a t f F k l b c := by
  have he : HasSum (fun j => coeff a t j * wheel F k l j)
      (deriv f t - 2*(coeff a t k*b + coeff a t l*c)) := by
    refine (h.series.sub (((hasSum_ite_eq k (coeff a t k*b)).add
      (hasSum_ite_eq l (coeff a t l*c))).mul_left 2)).congr_fun ?_
    intro j
    rw [hs]
    by_cases hk : j = k
    · subst k
      by_cases hl : j = l
      · subst l; simp; ring
      simp [hl,Ne.symm hl]; ring
    by_cases hl : j = l
    · subst l; simp [hk,Ne.symm hk]; ring
    simp [hk,hl,Ne.symm hk,Ne.symm hl]
  refine ⟨he.summable,?_⟩
  rw [rotation,he.tsum_eq,sub_add_cancel]
  exact h.diff.hasDerivAt

variable [IsFiniteMeasure μ] {A : Ω → ℝ} {Y : ℝ → Channels Ω}
variable (h : Equation μ a t A Y) (hb : Balanced μ (Y t))
include h hb

theorem plain_cycle (k l : I) :
    Cycle a t (fun s => plain μ (Y s) k l) (triangle μ (Y t)) k l
      (plain μ (Y t) k l * Z μ (Y t) k) (plain μ (Y t) k l * Z μ (Y t) l) := by
  have hi : Integrable (1 : Ω → ℝ) μ := integrable_const _
  refine cycle_of_trace ((h.rows k l).value.pair_trace (h.rows l k).value hi hi
    (by simpa using hi)) ?_
  intro j
  simp only [Slot.chain]
  rw [pair_swap,plain_chain hb,plain_chain hb,plain_swap μ (Y t) k l,wheel]
  ring

theorem marked_cycle (k l : I) :
    Cycle a t (fun s => marked μ (Y s) k l) (variation μ (Y t)) k l
      (vertex μ (Y t) k l k) (vertex μ (Y t) k l l) := by
  refine cycle_of_trace ((h.rows k l).double (h.rows l k)) ?_
  intro j
  rw [d2_swap,chain_source2 (h.rows l k) (h.rows k j) (h.rows j l),
    chain_source2 (h.rows k l) (h.rows l j) (h.rows j k),marked_chain hb,marked_chain hb,wheel]
  simp only [vertex,plain_swap μ (Y t) k l,marked_swap μ (Y t) k l]
  ring

end Critical.Tangent.Cubic.Feed
