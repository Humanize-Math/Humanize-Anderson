import Critical.RadialControl
import Critical.CapHistory

/-! Synchronize the physical microscopic radius with the first scheduled
time. The expected height of the actual field agrees with the initial
shooting observable before any cap argument. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance radialStartFacts : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm Topology



open Alarm.Mass

variable (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
  (hd : β ≤ 10*q.δ)

theorem shooting_box (φ : UnitTorusMollifier) (hL : 0 ≤ L) (hb : 0 < B) (hK : 0 < K)
    (minimum : ℝ) :
    ∃ b : MassBox φ, b.clip = B ∧ b.B = K ∧ minimum ≤ b.M ∧
      ∀ i, b.time i = micro (L+1) B i := by
  let c := Real.sqrt ((1/8)/(L+1+B+1))
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have he : c^2 = (1/8)/(L+1+B+1) := Real.sq_sqrt (by positivity)
  let w := 100*K + (4/3)*c^4*φ.exists_initialNoiseTest_scale.choose^2 + 1
  let α := (c*Real.exp (-1))^2
  have ha : 0 < α := by unfold α; positivity
  have hw : 0 < w := by unfold w; positivity
  let M := max minimum (w/α)
  have hM : 0 < M := (div_pos hw ha).trans_le (le_max_right _ _)
  have hs : B*c^2 ≤ 1/8 := by
    rw [he,← mul_div_assoc,div_le_iff₀ (by positivity : 0 < L+1+B+1)]
    linarith
  have hw' : w ≤ α*M := by
    rw [mul_comm]
    exact (div_le_iff₀ ha).mp (le_max_right _ _)
  refine ⟨⟨K,M,B,c,⟨hK,hM,hb.le,hc⟩,hs,hw'⟩,rfl,rfl,le_max_left _ _,?_⟩
  intro i
  change (c * i.stripRatio * i.ε)^2 = _
  rw [i.radius_eq,mul_pow,he,sq,← Real.exp_add,micro,
    show -(⌊i.length⌋₊+1:ℝ) + -(⌊i.length⌋₊+1:ℝ) = -2*(⌊i.length⌋₊+1:ℝ) by ring]
  rw [div_mul_eq_div_div]
  ring

theorem starting_green (hG : p.G = 1) {t : ℝ} (ht : 0 < t) :
    green (Readout.reference p) t = cutoffGreen 1 t zero_lt_one ht := by
  ext f : 1
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [green_repr _ ht,cutoffGreen_repr,
    show (Readout.reference p).ω k = matrixSymbol p.G k from rfl,hG,matrixSymbol_one]

include ht hp hd in
theorem entrance_track (b : MassBox φ) (hb : b.clip = B)
    (he : b.time p.i = micro (L+1) B p.i) (hG : p.G = 1) :
    m.track W φ q p r h 0 (r.logPoint 0) = p.i.variance * b.value (Seed.copy W 0) p.i p.c := by
  have hi := m.track_integrable W φ q p r h ht hp hd (Nat.zero_le _) (r.arc_left 0)
  have hs : radiusTime (r.logPoint 0) = b.time p.i := by
    refine Eq.trans ?_ (r.start.trans he.symm)
    rw [Mesh.logPoint,min_eq_left (Nat.zero_le _),radiusTime,
      Real.exp_log (Real.sqrt_pos.mpr (r.pos _)),Real.sq_sqrt (r.pos _).le]
  rw [track,arcMean,Complex.re_ofReal_mul,MassBox.value,
    mul_div_cancel₀ _ p.i.variance_pos.ne',hs]
  unfold microscopicInitialMean
  refine congrArg (b.time p.i * ·) ?_
  refine (integral_re (𝕜 := ℂ) hi).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with z
  change (arcEntry (Readout.reference p) (m.reached W φ q p r h 0).start (r.logPoint 0) z).re = _
  rw [arcEntry,arcPotential,hs,starting_green p hG (b.time_positive _),
    m.initial_potential W φ q p r h z,neg_neg,hb]
  rfl

end Critical.Shield.Method
