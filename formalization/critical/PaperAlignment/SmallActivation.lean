import PaperAlignment.SmallInputs

/-! Appendix T, activation case of one small input ball. The choice of
the radius constant precedes both the inverse power and the moment order. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance smallActivationInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 380000
set_option synthInstance.maxHeartbeats 90000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β N K B L J : ℝ} {q : Plan β} {m : Method q.setup}
open Alarm.OffBall Vary MeanPath Spatial SmallBall
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

def SmallConclusion {α : Type} [MeasurableSpace α] (μ : Measure α)
    (D : MeasurableSpace α) (E : Set α) (n N H : ℝ) : Prop :=
  SmallBall.Tail μ D E (n^(-N)) (Real.exp (-H*n)) ∧
  ∀ (p : ℝ), 2 ≤ p → ∀ (Z : α → ℂ), Measurable[D] Z →
    Integrable (fun z => ‖Z z‖^p) μ → Integrable (fun z => ‖Z z‖^(2*p)) μ →
    (∫ z, ‖E.indicator Z z‖^p ∂μ)^(1/p) ≤
      n^(-N/p)*(∫ z, ‖Z z‖^p ∂μ)^(1/p) +
      Real.exp (-H*n/(2*p))*(∫ z, ‖Z z‖^(2*p) ∂μ)^(1/(2*p))

theorem active_cell_bad (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup)
    {i : Cutoff} {c x : ℝ} {G : KineticMatrix}
    (hG : matrixCube G (1/8)) (hn : 0 < (⌊i.length⌋₊:ℝ))
    (r : Mesh q.setup N (micro L B i)) (j : ℕ) (u : Fin (r.tiles j).n) :
    CellBad W φ (physical W φ m L B N i c x hG hn r) j u
      (m.active W φ i r B c (matrixKinetic G hG) (matrixHeat G hG) hn j u) := by
  let a := physical W φ m L B N i c x hG hn r
  exact ⟨⟨_,m.event_measurable i r B c (matrixKinetic G hG) (matrixHeat G hG) hn j u,
      m.active_eq W φ i r B c (matrixKinetic G hG) (matrixHeat G hG) hn j u⟩,
    (m.alarms W r (matrixHeat G hG) hn (original W φ i B c (matrixKinetic G hG)) j u).trans
      (a.site j u).included⟩

private theorem local_norm {α : Type} {D : MeasurableSpace α} {Z : α → ℂ}
    (h : Measurable[D] Z) : Measurable[D] (fun z => ‖Z z‖) := by
  letI : MeasurableSpace α := D
  exact h.norm

theorem paper_small_activation [StandardBorelSpace Ω] [Nonempty Ω]
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (L : ℝ) (hl : 0 ≤ L+1)
    (hu : β ≤ 1/100000000) {H : ℝ} (hH : 0 ≤ H) :
    ∀ᶠ B in atTop, ∀ (q : Plan β) (m : Method q.setup), Family m → 103 < m.H →
      q.δ ≤ β → ∀ A J : ℝ, ∃ κ > 0, ∀ N : ℝ, ∀ᶠ n in atTop,
      ∀ a : Course (Space Ω) m, a.i.length = n → AdmissibleRecord W φ q m L B J a →
      withinCap a P (A*a.i.variance) a.r.k →
      ∀ j < a.r.k, m.padding φ a.i a.r 0 ≤ κ*Real.sqrt (a.r.t (j+1)) →
      ∀ (u : Fin (a.r.tiles j).n) (S : Set (Space Ω)), CellBad W φ a j u S →
      ∀ (x : UnitTorus) (R : ℝ), R ≤ Real.sqrt (a.r.t (j+1))*n^(-20:ℝ) →
      SmallConclusion ν₀ (rawInfo W (Metric.closedBall x R)).space (restore W ⁻¹' S) n N H := by
  filter_upwards [paper_small_inputs W φ L hl hu hH] with B he
  intro q m d hh hδ A J
  obtain ⟨κ,hκ,h⟩ := he q m d hh hδ A J
  refine ⟨κ,hκ,?_⟩
  intro N
  have ht := tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 20)
  filter_upwards [h,exp_to_power hκ N,ht.eventually (gt_mem_nhds hκ)] with n hn hpow hn'
  intro a ha hr hcap j hj hp u S hS x R hR
  have hh : R ≤ κ*Real.sqrt (a.r.t (j+1)) := hR.trans (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hn'.le (Real.sqrt_nonneg _))
  have hs := hn a ha hr hcap j hj hp u S hS x R hh
  rw [ha] at hs
  have he := hs.mono hpow
  have hm : MeasurableSet (restore W ⁻¹' S) := by
    obtain ⟨U,hu,hU⟩ := hS.1
    rw [hU]
    exact (hu.preimage (m.data_measurable _ _ _ _ _)).preimage (restore_measurable _)
  exact ⟨he, fun _ hp _ hz hi hj =>
    he.product (rawInfo W (Metric.closedBall x R)).le hm
      (a.i.length_pos.trans_eq ha) hp (local_norm hz) hi hj⟩

#print axioms paper_small_activation
end Critical.Shield.Method
