import PaperAlignment.EarlierDriftAssign
import PaperAlignment.EarlierDriftRMS

/-! Conversion of single-site approximate locality at the earlier boundary to a weighted difference estimate. -/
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


open Shot
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)


local notation "UV" => UnitTorusL2
variable {X : TangentV} {r κ : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "σ₀" => scaling w A (r₀) X

open Alarm.OffBall

private theorem earlier_resampled {F G : (ℕ → Ω) → ℂ}
    {U : Set UnitTorus} {S : Set (ℕ → Ω)} (hS : MeasurableSet S) {D : ℝ}
    (hG : Measurable[(rawInfo W U).space] G)
    (h : Bound ((ν₀).restrict S) 128 (fun z => F z-G z) D) :
    Capped ((twins W U).restrict (S ×ˢ S)) 128 (fun z => F z.1-F z.2) (2*D) := by
  let hc := (rawInfo W U).le
  refine (cap_on_twins (Twin.first ν₀ hc) (Twin.second ν₀ hc) hS h.capped).major ?_
  filter_upwards [ae_restrict_of_ae (Twin.same ν₀ hc hG)] with z hz
  rw [hz,sub_sub_sub_cancel_right]

private theorem earlier_measured_norm {Γ : Type} [MeasurableSpace Γ] {ρ : Measure Γ}
    {U : Γ → ℝ} {F : Γ → ℂ} {D σ : ℝ} (hσ : 0 < σ)
    (hm : Measurable U) (hv : ∀ᵐ z ∂ρ, U z = ‖F z‖/σ) (h : Capped ρ 128 F D) :
    Bound ρ 128 U (D/σ) := by
  obtain ⟨Y,hY,hy⟩ := h
  have hc := hY.norm.scale σ⁻¹
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ σ⁻¹),←div_eq_inv_mul] at hc
  refine hc.major hm.aestronglyMeasurable ?_
  filter_upwards [hy,hv] with z hz he
  rw [he,smul_eq_mul,←div_eq_inv_mul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖F z‖/σ),
    Real.norm_of_nonneg (by positivity : 0 ≤ ‖Y z‖/σ)]
  exact div_le_div_of_nonneg_right (hz.trans (le_abs_self _)) hσ.le

theorem earlier_drift_local (hi : i ≤ endIndex) (X : TangentV) {r κ m₀ : ℝ}
    (p : PT) (hr : 0 < r) (hk : 0 < κ) (hm : 0 ≤ m₀)
    {U : Set UnitTorus} {D : ℝ}
    (h : ∀ u : PT, let a := s.scheduled d.fit d.small hi
      Bound ((ν₀).restrict ((h₀).safe (ind i))) 128 (d.rowEntry hi X a.bound a.arc u) D)
    (hl : ∀ u : PT, dist u.1 p.1 ≤ m₀*r/2 →
      let a := s.scheduled d.fit d.small hi
      ∃ V : (ℕ → Ω) → ℂ, Measurable[(rawInfo W U).space] V ∧
        Bound ((ν₀).restrict ((h₀).safe (ind i))) 128
          (fun z => d.rowEntry hi X a.bound a.arc u z-V z) (Real.exp (-(κ/6*m₀))*D)) :
    let b := d.site hi
    let T := d.current hi hi X
    let S := (h₀).safe (ind i)
    let W₀ (z : (ℕ → Ω) × (ℕ → Ω)) := tapered (ν₂) (earlierPairFee p r κ)
      (fun u => ‖Reading.report b.positive (T z.1-T z.2) u‖ / (scaling w A (r₀) X))
    Bound ((twins W U).restrict (S ×ˢ S)) 128 W₀
      (radialCost (half_pos hk)*r^4*(Real.exp (-(κ/6*m₀))*(2*D/(scaling w A (r₀) X)))) := by
  intro b T S W₀
  let hc := (rawInfo W U).le
  have hσ := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hs : MeasurableSet S := (h₀).safe_meas (s.scheduled d.fit d.small hi).bound
  obtain ⟨V,hV,hv⟩ := d.earlier_drift_assign hi X (Twin.first ν₀ hc) (Twin.second ν₀ hc)
  let a := s.scheduled d.fit d.small hi
  have hv₀ (u : PT) : Measurable (V u) := hV.comp (measurable_const.prodMk measurable_id)
  have he (u : PT) : ∀ᵐ z ∂(twins W U).restrict (S ×ˢ S), V u z =
      ‖d.rowEntry hi X a.bound a.arc u z.1-d.rowEntry hi X a.bound a.arc u z.2‖ /
        (scaling w A (r₀) X) := by
    filter_upwards [hv] with z hz
    rw [hz u,d.earlier_drift_row]
  have hb (u : PT) := earlier_measured_norm hσ (hv₀ u) (he u)
    (cap_on_twins (Twin.first ν₀ hc) (Twin.second ν₀ hc) hs (h u).capped)
  have hu (u : PT) (hdu : dist u.1 p.1 ≤ m₀*r/2) :
      Bound ((twins W U).restrict (S ×ˢ S)) 128 (V u)
        (Real.exp (-(κ/6*m₀))*(2*D/(scaling w A (r₀) X))) := by
    obtain ⟨Y,hY,hy⟩ := hl u hdu
    exact (earlier_measured_norm hσ (hv₀ u) (he u) (earlier_resampled hs hY hy)).mono
      (le_of_eq (by unfold scaling; ring))
  have hh := earlier_pair_local hV hb p hr hk hm hu
  have hx : (fun z => tapered (ν₂) (earlierPairFee p r κ) (fun u => V u z)) =ᵐ[
      (twins W U).restrict (S ×ˢ S)] W₀ := by
    filter_upwards [hv] with z hz
    simp_rw [hz]
    rfl
  exact ⟨hh.pos,hh.measured.congr hx,(eLpNorm_congr_ae hx.symm).trans_le hh.upper⟩

end Board
end Gauge
end Critical.Shield.Method.Vary