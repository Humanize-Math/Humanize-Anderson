import Critical.OuterLocalization
import PaperAlignment.ShapeSegment

/-! The two constants of the recorded corrector estimates depend
on the common support and supremum bounds of a segment. Its large-mass
exclusion is therefore uniform, including the kinetic matrix and the
physical coupling in the full clock corridor. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology Setup
open scoped FixedMass InnerProductSpace ComplexConjugate ENNReal
local instance instShapeExitOuterFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance instShapeExitOuterSep : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
universe v
variable {Ω : Type v} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ ψ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
open TwoLoop.Return.FinitePart Set

theorem segment_cost : ∀ f : UnitTorusL2, RealProbe f → ∃ K : ℝ, 0 < K ∧
    ∀ᶠ N in atTop, ∀ {t : ℝ} (hh : t ∈ Icc (0:ℝ) 1), ∀ i, Record.Corridor N i →
      ∀ G (hG : matrixCube G (1/8)) (b : Probe f),
        (physical (segment φ ψ t hh) W i G hG).Estimates b (P : Measure Ω) (threshold (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩)) K := by
  intro f hf
  obtain ⟨C,hC,hp⟩ := probe_cost.{v} hf
  let χ₀ := segment φ ψ 0 ⟨le_rfl,zero_le_one⟩
  let m := ((2 * χ₀.radius)^2 * χ₀.bound)^2
  have hm : 0 ≤ m := sq_nonneg _
  let n := noiseCost χ₀
  have hn : 0 ≤ n := by unfold n noiseCost; positivity
  let A := both (sourceCost m n)
  have hA : 0 ≤ A := both_nonneg (sourceCost_nonneg hm hn)
  refine ⟨budget A (n*A) C (counterCost m),budget_pos hA (mul_nonneg hn hA),?_⟩
  filter_upwards [small.{v},
    Real.tendsto_exp_atTop.eventually (eventually_gt_atTop (2 * χ₀.radius))]
    with N hs hball
  intro t hh i hi G hG b
  let χ := segment φ ψ t hh
  change 2 * χ.radius < Real.exp N at hball
  let d := physical χ W i G hG
  have he : Real.exp N = 1 / i.ε := by
    rw [← hi.length]
    exact Real.exp_log (one_div_pos.mpr i.positive)
  rw [he,lt_div_iff₀ i.positive] at hball
  have hcell : i.ε * χ.radius < 1 / 2 := by linarith
  obtain ⟨h₁,h₂,h₃⟩ := hp b d
  exact actual_estimates χ W i G hG (b := b) (C := C) (hs d hi) ⟨hC,h₁,h₂,h₃⟩ hm hn
    (noise_second χ W i hcell)
    (fun _ h => (v_chaos χ W i G hG).multiply (a := d) (φ := χ) rfl hcell h)
    (fun _ h => (w_chaos χ W i G hG (d.contraction (P : Measure Ω))).multiply
      (a := d) (φ := χ) rfl hcell h)

open Readout

private theorem segment_scale_gap {i : Cutoff} {N : ℝ} (h : Record.Corridor N i) :
    i.ε ≤ (coupling i.strength i.ε)^2 := by
  let g := coupling i.strength i.ε
  have hg : 0 < g := div_pos i.coupling_pos (Real.sqrt_pos.mpr i.length_pos)
  have he : i.y = 2*Real.pi^2 * (g⁻¹)^2 := i.reciprocal
  have hp : 1 ≤ Real.pi^2 := by nlinarith only [Real.one_le_pi_div_two]
  have hu : (g⁻¹)^2 ≤ N := by
    linarith only [he,h.upper,le_mul_of_one_le_left (sq_nonneg (g⁻¹)) hp]
  have hl : N ≤ i.ε⁻¹ := by
    rw [← h.length]
    change Real.log (1/i.ε) ≤ _
    rw [one_div]
    linarith only [Real.log_le_sub_one_of_pos (inv_pos.mpr i.positive)]
  rw [inv_pow] at hu
  exact (inv_le_inv₀ (sq_pos_of_pos hg) i.positive).mp (hu.trans hl)

/-- The same small-coupling threshold works for all records in a
corridor, including records off the critical window. -/
private theorem segment_rate (f : UnitTorusL2) (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℝ in atTop, ∀ i, Record.Corridor N i →
      let g := coupling i.strength i.ε
      let G := g^2/(2*i.ε^2)
      g^(5/4:ℝ)/g*boundaryGaussianFirstAbs +
        ((2*(64*C*g^(7/4:ℝ)) + 2*(64*C*g^(43/8:ℝ)/i.ε^4)/G^2)/g^(5/4:ℝ) +
          1/G*‖f‖^2) < δ := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhdsWithin_iff.mp (physical_stay_rate f (64*C) hδ)
  filter_upwards [eventually_gt_atTop ((2*Real.pi/r)^2)] with N hN
  intro i hi
  let g := coupling i.strength i.ε
  have hg : 0 < g := div_pos i.coupling_pos (Real.sqrt_pos.mpr i.length_pos)
  have hs : 2*Real.pi/r < Real.sqrt i.length := by
    rw [hi.length]
    exact (Real.lt_sqrt (by positivity)).mpr hN
  have hgr : g < r := by
    apply (div_lt_iff₀ (Real.sqrt_pos.mpr i.length_pos)).mpr
    rw [mul_comm]
    exact hi.strength.trans_lt ((div_lt_iff₀ hr).mp hs)
  have hin : g ∈ Metric.ball (0:ℝ) r ∩ Set.Ioi 0 :=
    ⟨by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hg] using hgr,hg⟩
  exact h hin i.ε _ _ i.positive (segment_scale_gap hi) le_rfl le_rfl

theorem uniform_recorded (f : UnitTorusL2) (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℝ in atTop, ∀ (φ : UnitTorusMollifier) {L : ℝ} (p : Record.Point N L) (b : Probe f) (J : ℝ),
      (record φ W p).Estimates b (P : Measure Ω) J C →
      (J+1)*p.g^2/p.i.ε^2 ≤ |p.c-1| → RecordResidual p φ W f δ := by
  filter_upwards [segment_rate f C hδ] with N hr
  intro φ L p b J h hm
  let a := record φ W p
  let I := a.contraction (P : Measure Ω)
  have hg := a.positive
  have he := p.i.positive
  refine ⟨a.g^(5/4:ℝ),p.c-1-a.g^2*I,a.g^2/(2*p.i.ε^2),a.costE (64*C),a.costD (64*C),
    a.trial b I,Real.rpow_pos_of_pos hg _,by positivity,h.gap hm,h.corrector,?_,hr p.i p.size⟩
  simp only [a,record_residual]
  exact ⟨(h.residual p.c).integrable,(h.residual p.c).bound⟩

variable {f : UnitTorusL2} {δ : ℝ}

theorem segment_recorded_exit (hf : RealProbe f) (hδ : 0 < δ) :
    ∀ᶠ N in atTop, ∀ {t : ℝ} (hh : t ∈ Icc (0:ℝ) 1), ∀ {L} (p : Record.Point N L),
      (threshold (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩)+1)*p.g^2/p.i.ε^2 ≤ |p.c-1| →
        ResidualExit P (RecordContour.original p (segment φ ψ t hh) W) f δ := by
  obtain ⟨b⟩ := probe hf
  obtain ⟨K,_,hk⟩ := segment_cost φ ψ W f hf
  filter_upwards [hk,uniform_recorded W f K hδ] with N hcost h
  intro t hh L p hc
  let χ := segment φ ψ t hh
  exact (h χ p b (threshold (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩))
    (hcost hh p.i p.size p.G (record χ W p).cube b) hc).exit

end Critical.Trajectory.FirstContact.Outer
end
