import PaperAlignment.EarlierPointBill
import PaperAlignment.EarlierBoxes

/-! The previous observation controls the old part of any point
on a continuous arc. Only the upper bound uses a block endpoint. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces

theorem point_bound_rate (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B M K₂ : ℝ) (n : ℕ) :
    ∃ g : LegRule q, ∀ᶠ N in atTop, ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M) {k i : ℕ} (hk : k ≤ Tangent.Radii.count N A θ)
      (hi : i ≤ k) (X : TangentV) {y : ℝ} (e : s.Shot y),
      Real.exp y ≤ Tangent.Radii.radius N A θ k →
      level s N θ i ≤ s.grid.firstFace y → d.ThermalReserve 256 →
      4*(d.site (hi.trans hk)).S ≤ (d.point e).S →
      (d.point e).S/(d.site (hi.trans hk)).S ≤ A^n →
      let r := Real.exp y
      let C := pulsePrice (d.point e).S (d.site (hi.trans hk)).S g.L A g.κ
      C*(2*A^25+5)^4 * (2*(A^2*(A^2*r)))^4 ≤ A^(n*5+123) ∧
      ∃ (H : d.Panel (hi.trans hk) X) (Y : (ℕ → Ω) → ℝ),
        Bound ν₀ 256 Y (Real.exp (-K₂*A)) ∧ ∀ᵐ z ∂ν₀,
        z ∈ d.room.self_of_nhds.safe (level s N θ i) →
        ∀ (x : UnitTorus) (p : UnitTorus × UnitTorus),
        dist p.1 x ≤ A^2*r → dist p.2 x ≤ A^2*r →
        (∀ t ∈ ({p.1,p.2} : Set UnitTorus), d.room.self_of_nhds.Vacant z t
          (A^2*r) (2*((d.site (hi.trans hk)).S/16)) (level s N θ i) (s.grid.firstFace y)) →
        ‖d.pointOld e (hi.trans hk) X z p‖ ≤ scaling w A (Tangent.Radii.radius N A θ 0) X *
          (C * H.sum x (A^2*r) g.κ z + Y z) := by
  obtain ⟨g⟩ := leg_rule q
  refine ⟨g,?_⟩
  have hr := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(2:ℕ)) (1/100)
    (by norm_num)).eventually (ge_mem_nhds zero_lt_one)
  obtain ⟨T,hT⟩ := eventually_atTop.1
    (((pulse_rates n g.hκ g.hγ g.L (historyExponent m) K₂).and hr).and
      (Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (4/β^2))))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (7:ℝ),eventually_ge_atTop (M+1),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100*Real.log 2))]
    with N hn hn' hM hN A θ s w d k i hk hi X y e hkm ht hres hb hratio r C
  have hA := s.pos
  have ha := hn'.trans d.fit.low
  obtain ⟨⟨hc,he⟩,hf⟩ := hT A (hn.trans d.fit.low)
  rw [Real.rpow_natCast,show -(1/100)*A = -A/100 by ring] at he
  obtain ⟨hl',hu',_⟩ := d.restart_cube hk ha (hM.trans d.fit.low) he
  have hu := (mul_le_mul_of_nonneg_left hkm (sq_nonneg A)).trans hu'
  have hl : Alarm.Thermal.Slender y := by
    unfold Alarm.Thermal.Slender at hl'
    rw [Real.exp_log (d.fit.pos hk)] at hl'
    exact ⟨hkm.trans hl'.1,(mul_le_mul_of_nonneg_left hkm (by positivity)).trans hl'.2⟩
  have ha' : (d.point e).S ≤ 1 := by
    rw [d.point_time]
    exact pow_le_one₀ (Real.exp_pos _).le hl.1
  have hi' := d.restart_floor (hi.trans hk) hN
  obtain ⟨hp,_,hv⟩ := hc (d.point_time e) ha' hi' hratio
  let a := d.point e
  let b := d.site (hi.trans hk)
  let L := pulseLoss a.S b.S g.L A g.γ
  have h₁ := a.positive
  have h₂ := b.positive
  have hL : 0 ≤ L := by unfold L pulseLoss; positivity
  have hC : 0 ≤ C := by
    change 0 ≤ pulsePrice a.S b.S g.L A g.κ
    unfold pulsePrice
    positivity
  obtain ⟨H⟩ := d.panel hres (hi.trans hk) X
  obtain ⟨Z,hZ,hz⟩ := d.operator_envelope hres (by decide) (hi.trans hk) X hf
  refine ⟨hp,H,_,(hZ.norm.scale L).mono ?_,?_⟩
  · rw [Real.norm_of_nonneg hL]
    refine le_trans (le_trans ?_ hv) (Real.exp_le_exp.mpr (by linarith only [hA]))
    apply le_add_of_nonneg_left
    exact mul_nonneg hC (by positivity)
  filter_upwards [H.point_bill g (by linarith only [ha]),hz] with z hq hz' hsafe
  exact hq hsafe _ hz' y e ht hl hu hb

#print axioms point_bound_rate

end Board
end Gauge
end Critical.Shield.Method.Vary