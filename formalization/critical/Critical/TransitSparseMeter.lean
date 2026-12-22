import Critical.TransitSparseToll
import Critical.TransitSparsePrice

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSparseMeterInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


namespace Sparse
open Room
variable (v : Input) (V : ℕ → (ℕ → Ω) → UnitTorusOperator)

/-- Local estimates concern the propagated original direction and
the inserted perturbations separately. Neither tests the accumulated
terminal derivative. -/
structure Estimates (i : ℕ) (D : ℝ) : Prop where
  free : Cost ν (fun z => sizeKernel (a₀) (sandwich (a₀) z v.2.1 (V i z)) ^ 2)
    (D / Real.exp (2*y)^3)
  interior : ∀ l ∈ Finset.Ico i (j₀),
    ∃ c : Fin (s.grid.tiles l).n → ℝ,
      (∀ j, 0 ≤ c j) ∧ (∑ j, c j) ≤ source β A v / s.grid.t (l+1) ∧
      ∀ j, AEStronglyMeasurable (amount p h v V l j) ν ∧
        eLpNorm (amount p h v V l j) 16 ν ≤ ENNReal.ofReal (c j)

variable {v V} {i : ℕ} {D : ℝ}

theorem paid_layer (hd : Estimates p h v V i D)
    (he : ∀ l < j₀, ∀ j, (ν₀).real (h.alarmCell l j) ≤
      Real.exp ((12/5)*s.grid.logPoint (l+1)+1))
    (l : ℕ) (hl : l ∈ Finset.Ico i (j₀)) :
    Paid ν (fun z => ∑ j, (h.alarmCell l j).indicator (amount p h v V l j) z)
      (price β A y v) := by
  obtain ⟨c,hc,hs,hj⟩ := hd.interior l hl
  have ha := (Finset.mem_Ico.mp hl).2
  have hr j : (ν).real (h.alarmCell l j) ≤ Real.exp ((12/5)*s.grid.logPoint (l+1)+1) :=
    (ENNReal.toReal_mono (measure_ne_top (ν₀) _) (Measure.restrict_le_self _)).trans (he l ha j)
  have ht : s.grid.t (l+1) = Real.exp (2*s.grid.logPoint (l+1)) := by
    have H := s.grid.logPoint_time (l+1)
    rw [min_eq_left (ha.trans_le p.bound), RealAxis.HeatSymbol.time,neg_neg] at H
    rw [two_mul,Real.exp_add,← sq,H]
  have hx : s.grid.logPoint (l+1) ≤ y :=
    (lt_of_not_ge fun hu => not_le.mpr ha (s.grid.first_le hu)).le
  intro g hg hg₀ L hl he'
  have hu := cells (h.occupied_meas l) hr hg hg₀ hl he' (fun j => (hj j).1)
    (amount_nn p h v V l) hc (fun j => (hj j).2) hs (by positivity)
  exact ⟨hu.1,hu.2.trans (mul_le_mul_of_nonneg_left (one_price v ht hx) hl)⟩

/-- The measured response only requires a second moment of the
unchanged-direction kernel and cellwise moments of later impulses. -/
theorem local_estimate (hi : i ≤ j₀) (hD : 0 ≤ D)
    (hr : D/Real.exp (2*y)^3 + ((j₀-i:ℕ):ℝ)*price β A y v ≤
      Rate v A (Real.exp (-A/9)) y)
    (he : ∀ l < j₀, ∀ j, (ν₀).real (h.alarmCell l j) ≤
      Real.exp ((12/5)*s.grid.logPoint (l+1)+1))
    (hd : Estimates p h v V i D)
    (hm : AEStronglyMeasurable (fun z => sandwich (a₀) z v.2.1 (V (j₀) z)) ν)
    (hm' : AEStronglyMeasurable (fun z => sandwich (a₀) z v.2.1 (V i z)) ν)
    (hp : ∀ᵐ z ∂ν, h.Follows z v (fun k => V k z) i (j₀)) :
    Local (a₀) ν (fun z => sandwich (a₀) z v.2.1 (V (j₀) z))
      (Rate v A (Real.exp (-A/9)) y) := by
  have hμ : (ν).real univ ≤ 1 := by
    refine (ENNReal.toReal_mono (measure_ne_top (ν₀) _) (Measure.restrict_le_self _)).trans ?_
    simp
  have ht := Paid.sq hμ (div_nonneg hD (by positivity)) (sizeKernel_meas (a₀) hm')
    (fun z => sizeKernel_nn (a₀) _) hd.free
  refine combine (a₀) hm (hp.mono fun z hz => dominates p h v V hi z hz) ht
    (paid_layer p h hd he) ?_
  rw [Nat.card_Ico]
  exact hr

end Sparse


end Gauge.Shot
end Critical.Shield.Method.Vary
