import Critical.TransitFilteredBasis

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSparseNarrowInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/-- A common upper bill for each cell. The definition admits either
the one-step expansion or a split at a narrow heating radius. -/
def CellsBound : Prop := Assigned p r h v V

variable {v V}

include p in
theorem joint_layer (τ : ∀ l, Fin (s.grid.tiles l).n → (ℕ → Ω) → ℝ)
    (hd : ∀ l ∈ Finset.Ico (i₀) (j₀),
    ∃ (c : Fin (s.grid.tiles l).n → ℝ) (F : Fin (s.grid.tiles l).n → (ℕ → Ω) → ℝ),
      (∀ j, 0 ≤ c j) ∧ (∑ j, c j) ≤ source β A v / s.grid.t (l+1) ∧
      ∀ j, (∀ z, 0 ≤ F j z) ∧ AEStronglyMeasurable (F j) ν ∧
        eLpNorm (F j) 16 ν ≤ ENNReal.ofReal (c j) ∧
        ∀ᵐ z ∂ν, z ∈ h.alarmCell l j → τ l j z ≤ F j z)
    (he : ∀ l < j₀, ∀ j, (ν₀).real (h.alarmCell l j) ≤
      Real.exp ((12/5)*s.grid.logPoint (l+1)+1))
    (l : ℕ) (hl : l ∈ Finset.Ico (i₀) (j₀)) :
    ∃ F : (ℕ → Ω) → ℝ, (∀ᵐ z ∂ν,
      ∑ j, (h.alarmCell l j).indicator (τ l j) z ≤ F z) ∧
      Paid ν F (price β A y v) := by
  obtain ⟨c,F,hc,hs,hj⟩ := hd l hl
  refine ⟨fun z => ∑ j, (h.alarmCell l j).indicator (F j) z,?_,?_⟩
  · filter_upwards [ae_all_iff.mpr (fun j => (hj j).2.2.2)] with z hz
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hx : z ∈ h.alarmCell l i
    · simpa only [indicator_of_mem hx] using hz i hx
    · simp [hx]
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
  have hu := cells (h.occupied_meas l) hr hg hg₀ hl he' (fun j => (hj j).2.1)
    (fun j => (hj j).1) hc (fun j => (hj j).2.2.1) hs (by positivity)
  exact ⟨hu.1,hu.2.trans (mul_le_mul_of_nonneg_left (one_price v ht hx) hl)⟩


def Principal (v : Input)
    (V : ℕ → (ℕ → Ω) → UnitTorusOperator) (D : ℝ) :=
  Cost ((ν₀).restrict (h.safe (i₀))) (fun z =>
    (b₀).S^6 * energy (warm_pos (b₀).positive) (sandwich (b₀) z v.2.1 (V (i₀) z))) D

theorem narrow {D : ℝ} (hd : 0 ≤ D)
    (ha : Threshold q 0 (5*A/4)) (ha' : 900 ≤ A)
    (hx : -A/88 ≤ x) (hx' : x ≤ -A/90) (hy : -A/100 ≤ y) (hy' : y ≤ 0)
    (hr : (Real.exp (A/8)*D + Real.exp (-A/7))/Real.exp (2*y)^3 +
        (((j₀)-(i₀):ℕ):ℝ)*price β A y v ≤ Rate v A (Real.exp (-A/9)) y)
    (he : ∀ l < j₀, ∀ j, (ν₀).real (h.alarmCell l j) ≤
      Real.exp ((12/5)*s.grid.logPoint (l+1)+1))
    (h₁ : Principal r h v V D) (h₂ : CellsBound p r h v V)
    (hm : AEStronglyMeasurable (fun z => sandwich (a₀) z v.2.1 (V (j₀) z)) ν)
    (hp : ∀ᵐ z ∂ν, h.Follows z v (fun k => V k z) (i₀) (j₀)) :
    Local (a₀) ν (fun z => sandwich (a₀) z v.2.1 (V (j₀) z))
      (Rate v A (Real.exp (-A/9)) y) := by
  have hi : i₀ ≤ j₀ := p.face_le (by linarith only [s.pos,hx',hy])
  have hs : h.safe (j₀) ⊆ h.safe (i₀) := by
    intro z hz h'
    apply hz
    rcases h' with h'|h'
    · exact Or.inl h'
    obtain ⟨l,hl,he⟩ := mem_iUnion₂.mp h'
    exact Or.inr (mem_iUnion₂.mpr ⟨l,Finset.range_mono hi hl,he⟩)
  have hμ : (ν).real univ ≤ 1 := by
    refine (ENNReal.toReal_mono (measure_ne_top (ν₀) _) (Measure.restrict_le_self _)).trans ?_
    simp
  obtain ⟨ht,hl,hC⟩ := smooth_budget p r h ha ha' hx hx' hy hy'
  let T z := sandwich (b₀) z v.2.1 (V (i₀) z)
  have hcost : Cost ν (fun z => (b₀).S^6 * energy (warm_pos (b₀).positive) (T z)) D :=
    Cost.restrict h₁ (fun z => mul_nonneg (by positivity)
      (integral_nonneg (fun _ => sq_nonneg _))) (Measure.restrict_mono hs le_rfl)
  have hpaid := energy_paid (a₀) (b₀) (C:=ratio A/(a₀).S) hμ hd hcost
  obtain ⟨τ,hfold,h₂⟩ := h₂
  classical
  let G (l : ℕ) := if hl : l ∈ Finset.Ico (i₀) (j₀) then
      (joint_layer p h τ h₂ he l hl).choose else 0
  have hg (l : ℕ) (hl : l ∈ Finset.Ico (i₀) (j₀)) :
      (∀ᵐ z ∂ν, ∑ j, (h.alarmCell l j).indicator (τ l j) z ≤ G l z) ∧
        Paid ν (G l) (price β A y v) := by
    simp only [G, dif_pos hl]
    exact (joint_layer p h τ h₂ he l hl).choose_spec
  have hgl := ae_all_iff.mpr fun l => ae_all_iff.mpr fun hl => (hg l hl).1
  have htotal := (hp.and hgl).mono fun z hz => (hfold hi z hz.1).trans
    (add_le_add (smooth_bound (a₀) (b₀) z hl (hC hl) (T z)) (Finset.sum_le_sum hz.2))
  refine combine (a₀) hm htotal hpaid (fun l h => (hg l h).2) ?_
  rw [Nat.card_Ico]
  exact (add_le_add (first_charge p r h hd ht) le_rfl).trans hr

end Sparse


end Gauge.Shot
end Critical.Shield.Method.Vary
