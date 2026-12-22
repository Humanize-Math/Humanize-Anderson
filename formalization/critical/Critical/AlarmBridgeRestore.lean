import Critical.AlarmBridgeFourth
import Critical.AlarmBridgePay
import Critical.RollingLaw
import Critical.SpatialReset

/-! The screened response of a restored sample has the same law as
the response on the finite tape. This is only an identity in law
after passing through the tape. -/
noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance alarmBridgeRestoreInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 255000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace MassRay
variable (b : MassRay W φ m B N) {c v : ℝ} {k : ℕ}

variable {y : Contact (Space Ω) β}
local notation "μ₀" => (Seed.product P : Measure (ℕ → Ω))

theorem restored (hc : |c| ≤ 2*Real.exp (2*N))
    (hy : Reset.Solution (b.courseAt c) b.r.k (b.r.logPoint b.r.k) y) :
    IdentDistrib (fun z => (b.reached c).G z zeroMode)
      (fun z => y.G z zeroMode) μ₀ (supply P) := by
  let T := m.data W φ b.p.i b.r b.r.k
  have he (z : Space Ω) : (b.staged c).A (T z) = y.b.A z := by
    rw [hy.phase,staged,show compress N c = c from Secant.Mass.clamp_id (abs_le.mp hc)]
    exact m.same_start W φ b.p.i b.r B c b.p.kinetic (Readout.reference b.p)
      b.start.good.2.1.1 b.r.k b.r.k le_rfl z
  have ha : (b.reached c).a = y.a := hy.symbol.symm
  have hs : (b.reached c).s = y.s := neg_injective ((neg_neg _).trans hy.time.symm)
  have hw (z : ℕ → Ω) : (b.reached c).G z = y.G (restore W z) := by
    apply ((b.reached c).inverse z).unique
    rw [Contact.T,ha,hs,← b.equality,he]
    exact y.inverse _
  obtain ⟨G,hG,hg⟩ := tape_inverse (T:=T) (b.staged c) (y.a.L y.s) y.G
    (fun z => by rw [he]; exact y.inverse z)
  have hl := (image_law (m.data_measurable W φ b.p.i b.r b.r.k) (restore_measurable W)
    (m.restore_law W φ b.p.i b.r b.r.k)).comp (hG.apply_continuousLinearMap zeroMode)
  unfold T at hg
  simp only [Function.comp_def,hg] at hl
  simp only [hw]
  exact hl

def smoothFourth (c : ℝ) :=
  ∀ k < b.r.k, TerminalFourth μ₀
    (fun z => smoothAt b.r b.start.good.2.1.1 k ((b.reached c).G z zeroMode))
      ((factor β N)^2*Reset.fourthFee β N)

theorem restore_fourth (hc : |c| ≤ 2*Real.exp (2*N))
    (hy : Reset.Solution (b.courseAt c) b.r.k (b.r.logPoint b.r.k) y)
    (hu : b.r.t (k+1)/(⌊b.p.i.length⌋₊:ℝ)^2 ≤ 1)
    (hf : TerminalFourth (supply P) (fun z => smoothAt b.r b.start.good.2.1.1 k (y.response z))
      (Reset.fourthFee β N)) :
    TerminalFourth μ₀
      (fun z => smoothAt b.r b.start.good.2.1.1 k ((b.reached c).G z zeroMode))
      ((factor β N)^2*Reset.fourthFee β N) := by
  have hs : (b.reached c).s = y.s := neg_injective ((neg_neg _).trans hy.time.symm)
  have hb : y.base = factor β N := by
    have hh := b.time c
    rw [Contact.S,hs] at hh
    exact congrArg (fun t => cutoffGreenSymbol t 1) hh
  let Φ := smoothAt b.r b.start.good.2.1.1 k
  have he (z : Space Ω) : ((factor β N :ℝ):ℂ) • Φ (y.response z) = Φ (y.G z zeroMode) := by
    rw [Contact.response,← hb,← map_smul,smul_smul,←Complex.ofReal_mul,
      mul_inv_cancel₀ y.base_pos.ne',Complex.ofReal_one,one_smul]
    rfl
  have hw := Reset.rescale_fourth (k:=factor β N) hf
  change TerminalFourth _ (fun z => (_:ℂ) • Φ (y.response z)) _ at hw
  simp_rw [he] at hw
  have hl := (b.restored hc hy).comp (Screen.CutHeat.continuous_fourth
    (div_pos (b.r.pos (k+1)) (sq_pos_of_pos b.start.good.2.1.1))
    (χ_measurable (b.r.t (k+1))) (χ_range (b.r.t (k+1)))).measurable
  exact ⟨.of_forall fun _ => Reset.heat_fourth_int (b.r.pos (k+1)) b.start.good.2.1.1 hu _,
    hl.integrable_iff.mpr hw.random,hl.integral_eq.le.trans hw.high⟩

end MassRay
end Critical.Shield.Method.Vary

