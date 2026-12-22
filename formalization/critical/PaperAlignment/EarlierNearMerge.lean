import Critical.AnnulusFreeGradientTwinRegion
import PaperAlignment.EarlierNearGlobal
import PaperAlignment.EarlierNearRates

/-! Transfer from joint marked-site data to an actual physical board observation. -/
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


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)



local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y


variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)

variable {E : Set (ℕ → Ω)} {z : ℕ → Ω} {γ K₀ : ℝ}
open Alarm.OffBall Alarm.Selection

variable {v c ξ : ℝ} {F : Set (ℕ → Ω)}

theorem earlier_motion_merge (hB : 0 < B) (hy : y ≤ -β*A) (hu : 2 ≤ N)
    (hg : 0 < w.2.1.2.1) (hk : 0 < κ)
    (ha : d.MotionGradient e ((h₀).safe (obs) ∩ Eᶜ) κ (w.2.1.2.1*N^motionExponent))
    (hf : ∀ᵐ z ∂(ν₀).restrict ((h₀).safe (obs)), z ∉ F →
      (h₀).MotionRecord (MarkSite.ofShot hB e hy) (last+1) n z K v c C ξ γ (A^(1/64:ℝ)))
    (hr : let f := MarkSite.ofShot hB e hy
      ∀ {z z' : ℕ → Ω},
        (h₀).MotionRecord f (last+1) n z K v c C ξ γ (A^(1/64:ℝ)) →
        (h₀).MotionRecord f (last+1) n z' K v c C ξ γ (A^(1/64:ℝ)) →
        (h₀).MotionTests f (last+1) z (A^(1/64:ℝ)) → (h₀).MotionTests f (last+1) z' (A^(1/64:ℝ)) →
        ∀ (p : PT) (m₀ : ℝ), 0 ≤ m₀ → dist p.1 p.2 ≤ m₀*Real.exp y/8 →
        (h₀).sharedTape (obs) z z' p.1 (m₀*Real.exp y) →
        ∀ t : dir,
          ‖Reading.jump (obsA) z ((h₀).jointRate (π₀) (obs) z t) p -
            Reading.jump (obsA) z' ((h₀).jointRate (π₀) (obs) z' t) p‖ ≤
          w.2.1.2.1*A^(1/4:ℝ)*Real.exp (-(motionGap γ K₀ A m₀))*‖t‖) :
    d.MotionTwin e ((h₀).safe (obs) ∩ (E ∪ F)ᶜ) γ K₀ := by
  let f := MarkSite.ofShot hB e hy
  have H : A^(1/4:ℝ) ≤ N^(1:ℝ) := by
    have H₀ : 0 ≤ N := by linarith only [hu]
    have H₁ : 1 ≤ A := d.fit.positive.le.trans d.fit.low
    refine le_trans (Real.rpow_le_rpow_of_exponent_le H₁
      (by norm_num : (1/4:ℝ) ≤ 1/2)) ?_
    rw [←Real.sqrt_eq_rpow,Real.rpow_one]
    exact (Real.sqrt_le_iff).mpr ⟨H₀,d.fit.high.trans (by nlinarith only [hu])⟩
  have ha' : ∀ᵐ z ∂ν₀, z ∈ (h₀).safe (obs) ∩ (E ∪ F)ᶜ →
      (h₀).MotionRecord f (last+1) n z K v c C ξ γ (A^(1/64:ℝ)) ∧
        (h₀).MotionTests f (last+1) z (A^(1/64:ℝ)) := by
    filter_upwards [ha,(ae_restrict_iff' ((h₀).safe_meas e.bound)).mp hf] with z hz hz' h
    exact ⟨hz' h.1 (fun k => h.2 (.inr k)),d.earlier_test_global e hg.le hk
      (hz ⟨h.1,fun k => h.2 (.inl k)⟩).1⟩
  have hj : (obs) < s.grid.k := by
    by_contra! hle
    have he := s.grid.logPoint_mono hle
    rw [show s.grid.logPoint s.grid.k = -β*A from final_radius (s.sample 0)] at he
    exact (not_le_of_gt f.before) he
  intro u m₀ R hm hx hp
  let hU := (OffBall.rawInfo W (testing R u.1)).le
  filter_upwards [(Twin.first ν₀ hU).quasiMeasurePreserving.ae ha',
    (Twin.second ν₀ hU).quasiMeasurePreserving.ae ha',(h₀).twin_region hj u.1 hp]
    with z h₁ h₂ h₃ h₄ h₅ t
  obtain ⟨a,a'⟩ := h₁ h₄
  obtain ⟨b,b'⟩ := h₂ h₅
  refine (hr a b a' b' u m₀ hm hx h₃ t).trans ?_
  rw [mul_right_comm _ _ ‖t‖]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left H hg.le) (norm_nonneg _)) (Real.exp_pos _).le

end Board
end Gauge
end Critical.Shield.Method.Vary