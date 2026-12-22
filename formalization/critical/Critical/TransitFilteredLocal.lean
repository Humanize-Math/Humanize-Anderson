import Critical.TransitFilteredBudget

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFilteredLocalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Room Spatial

variable {v : Input} {V : ℕ → (ℕ → Ω) → UnitTorusOperator}

theorem filtered_local {C c D d : ℝ} (hd : 0 ≤ D)
    (ha : Threshold q 0 (5*A/4)) (ha' : 40000 ≤ A)
    (hx : -A/88 ≤ x) (hx' : x ≤ -A/90) (hy : -A/100 ≤ y) (hy' : y ≤ 0)
    (hr : (Real.exp (A/8)*D + Real.exp (-A/7))/Real.exp (2*y)^3 +
        (((j₀)-(i₀):ℕ):ℝ)*price β A y v ≤ Rate v A (Real.exp (-A/9)) y)
    (he : ∀ l < j₀, ∀ j, (ν₀).real (h.alarmCell l j) ≤
      Real.exp ((12/5)*s.grid.logPoint (l+1)+1))
    (h₁ : Principal r h v V D)
    (hc : Clearance A C c) (hD : D ≤ C*Real.exp (-6*A/25))
    (hf : FilteredCost ((ν₀).restrict (h.safe i₀)) (warm_pos (b₀).positive)
      (fun z => sandwich (b₀) z v.2.1 (V (i₀) z)) (Real.exp (c*A)) (D/(b₀).S^3))
    (hb : CanPay β d A)
    (hu : q.setup.M * (allowance β A * markedAllowance β A v +
      sensorFactor m * markedAllowance β A v * (allowance β A * allowance β A)) ≤
      source β A v)
    (hh : ActualPulse p h d)
    (ht : BoundaryMarks p r h v V)
    (hm : AEStronglyMeasurable (fun z => sandwich (a₀) z v.2.1 (V (j₀) z)) ν)
    (hp : ∀ᵐ z ∂ν, h.Follows z v (fun k => V k z) (i₀) (j₀)) :
    Local (a₀) ν (fun z => sandwich (a₀) z v.2.1 (V (j₀) z))
      (Rate v A (Real.exp (-A/9)) y) := by
  have hi : i₀ ≤ j₀ := p.face_le (by linarith only [s.pos,hx',hy])
  have hμ : (ν).real univ ≤ 1 := by
    refine (ENNReal.toReal_mono (measure_ne_top (ν₀) _) (Measure.restrict_le_self _)).trans ?_
    simp
  obtain ⟨hu₁,hl,hC⟩ := smooth_budget p r h ha (by linarith only [ha']) hx hx' hy hy'
  let T z := sandwich (b₀) z v.2.1 (V (i₀) z)
  have hcost : Cost ν (fun z => (b₀).S^6 * energy (warm_pos (b₀).positive) (T z)) D :=
    Cost.restrict h₁ (fun z => mul_nonneg (by positivity)
      (integral_nonneg (fun _ => sq_nonneg _))) (Measure.restrict_mono (later_safe h hi) le_rfl)
  have hpaid := energy_paid (a₀) (b₀) (C:=ratio A/(a₀).S) hμ hd hcost
  have hpairs := all_paired p r h v V ha ha' hx hx' hy hy' hc hD hf ht
  have hcol := hh
  have hgp (l : ℕ) (hl : l ∈ Finset.Ico (i₀) (j₀)) :
      ∃ G, (∀ᵐ z ∂ν, payAt p r h v V l z ≤ G z) ∧ Paid ν G (price β A y v) := by
    obtain ⟨hl₁,hl₂⟩ := Finset.mem_Ico.mp hl
    have hw := forward_full p h hy' hcol hb l hl₂ (pulse_lower r hx hl₁ (hl₂.trans_le p.bound))
    exact budget_layer p r h v V hu he l hl₂ (ht l hl).1 hw (hpairs l hl)
  choose! G hg using hgp
  have hgl := ae_all_iff.mpr fun l => ae_all_iff.mpr fun hl => (hg l hl).1
  have htotal := (hp.and hgl).mono fun z hz => (total_pay p r h v V hi z hz.1).trans
    (add_le_add (smooth_bound (a₀) (b₀) z hl (hC hl) (T z)) (Finset.sum_le_sum hz.2))
  refine combine (a₀) hm htotal hpaid (fun l h => (hg l h).2) ?_
  rw [Nat.card_Ico]
  exact (add_le_add (first_charge p r h hd hu₁) le_rfl).trans hr

end Sparse


end Gauge.Shot
end Critical.Shield.Method.Vary
