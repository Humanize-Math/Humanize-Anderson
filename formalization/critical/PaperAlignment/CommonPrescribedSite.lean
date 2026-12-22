import PaperAlignment.CommonPrescribedInterior
import Critical.AlarmMassScaleCost

/-! A fixed reference, including its endpoint at radius exp(-n/100).
Only the original microscopic data are needed to open the strip. -/
noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPrescribedSiteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}
local notation "μ" => Method.supply P
open Method Alarm.Mass

def terminalFace (a : Gauge W φ m B n) := a.grid.firstFace (-(n/100))

theorem terminal_spec (a : Gauge W φ m B n) (hβ : β ≤ 1/100) :
    terminalFace a ≤ a.grid.k ∧ -(n/100) ∈ a.grid.arc (terminalFace a) := by
  have h₀ : a.grid.logPoint 0 ≤ -n := by
    rw [Mesh.logPoint,min_eq_left (Nat.zero_le _),a.grid.start]
    have hτ := micro_sq_le (L:=2+1) (by norm_num) (a.start 0).hb (record a.pos 0).i
    have ht := micro_pos (a.start 0).hl (a.start 0).hb (record a.pos 0).i
    have he := Real.log_le_log (Real.sqrt_pos.mpr ht) (Real.sqrt_le_sqrt hτ)
    rwa [record_scale,Real.sqrt_sq (Real.exp_pos _).le,Real.log_exp] at he
  have he : a.grid.logPoint a.grid.k = -β*n := by
    rw [Mesh.logPoint,min_self,a.grid.stop,Real.sqrt_eq_rpow,← Real.exp_mul,Real.log_exp]
    ring
  exact a.grid.first_spec (h₀.trans (by linarith only [a.pos])) (by
    rw [he]
    linarith only [mul_le_mul_of_nonneg_right hβ a.pos.le])

structure AnchorSite (a : Gauge W φ m B n) (i : Cutoff) (x : State)
    (Gₐ : KineticMatrix) : Prop where
  interior : Interior a i.length x
  lower : 1 < i.length
  upper : i.length < n+2
  length : n ≤ i.length
  matrix : matrixCube Gₐ (1/8)
  index : terminalFace a ≤ a.grid.k
  arc : -(n/100) ∈ a.grid.arc (terminalFace a)

theorem site_of_near {i : Cutoff} {C : ℝ} (hC : 0 ≤ C) (hβ : β ≤ 1/100)
    (a : Gauge W φ m B n) (hn : n ≤ i.length) (hu : i.length ≤ (⌊n⌋₊:ℝ)+1)
    (hN : C * (2*Real.pi)^2 ≤ n) (hG : matrixCube Gₐ (1/128))
    (hnear : ∀ l k, |G x l k - Gₐ l k| ≤ (n^4)⁻¹)
    (hx : |i.y*Real.sqrt Gₐ.det/i.length - 1| ≤ 1/4)
    (hg : x.2.1 = coupling i.strength i.ε)
    (hm : |x.1 - 1| < C * x.2.1^2 * (i.ε⁻¹)^2/2) :
    AnchorSite a i x Gₐ := by
  obtain ⟨hj,hy⟩ := terminal_spec a hβ
  exact ⟨anchor_interior hC a hn hu hN hG hnear hx hg hm,
    by linarith only [a.large,hn],by linarith only [hu,Nat.floor_le a.pos.le],
    hn,enlarge hG (by norm_num),hj,hy⟩

#print axioms site_of_near
end Critical.Shield.Prescribed
