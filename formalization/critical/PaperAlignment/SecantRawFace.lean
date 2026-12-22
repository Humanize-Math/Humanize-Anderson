import Critical.TransitBoardRawAll
import PaperAlignment.SecantSafeStart

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantRawFaceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1000000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge

open Trajectory.Body.Link
variable {A R T D₀ l r L : ℝ} {p z : State} {v : Gauge W φ m B L}


open Secant.Mass OffBall


open LinearFlow LinearFlow.GridLine Coordinates
variable {m₀ : Coordinates.Kinetic} {C δ ξ ε H : ℝ} {Y₁ Y₂ : ℝ} {U₁ U₂ : Coordinates.Kinetic}
local notation "μ₀" => (supply P : Measure (Space Ω))


open TwoLoop.Physical TwoLoop.Return
open Trajectory.Chart (entries)
local notation "Input" => ℝ × State × State
variable {b x : State}



variable {c : ℝ → ℝ} {i k l₁ : ℕ} {t y : ℝ}


local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))

open Tangent
open Trajectory (RightSlope)
variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {Q X σ : ℝ} {e : State}
local notation "line₀" => secantPath p z c k i
local notation "pt₀" => secantInput L (line₀) r

open Tangent.Radii Tangent.Cylindrical.Local.Lattice
variable {θ S U V M : ℝ} {f : ℝ → State} {h : v.Room (-L,f r,0)}
variable {hb : β ≤ 1/100000000}

theorem raw_face (hi : MeanPath.Interior (v.sample x) P R 0)
    (hx : Trajectory.Body.Safe β J L x) (hf : v.FreeLevel x)
    (hstart : FirstStationary W φ m B (J/2) L K hb)
    (htime : 1 + Real.log (8*(2+1+B+1))/2 ≤ β*L/20)
    (d : Board v (-L,x,0) L θ M) (hg : 0 < x.2.1)
    (hgain : |2*e.2.1| + ‖e.2.2‖ ≤ U) :
    let X := fixedColumn (Tangent.Radii.radius L L θ 0) x.2.1 e
    |X.2.1| ≤ (U+|X.2.1|)/20 + |d.physicalReadings.m 0 X| := by
  intro X
  have hs := hstart.on_level hi hx hf htime d.fit
    (d.price d.cumulant d.fourth)
  have hline : |d.physicalReadings.m 0 X + X.2.1| ≤
      Tangent.expense X.2.1 (X.2.2.1/x.2.1) ‖X.2.2.2‖/20 :=
    (hs X rfl).2.1
  have h₀ : X.2.2.1/x.2.1 = -(2*e.2.1) := by
    change -e.2.1*(2*x.2.1)/x.2.1 = _
    rw [div_eq_iff hg.ne']
    ring
  have h₁ : ‖X.2.2.2‖ = ‖e.2.2‖ := norm_neg _
  rw [Tangent.expense,h₀,abs_neg,h₁,abs_norm] at hline
  have hz := abs_sub (d.physicalReadings.m 0 X + X.2.1) (d.physicalReadings.m 0 X)
  rw [add_sub_cancel_left] at hz
  linarith only [hgain,hline,hz]

theorem raw_speed_arc {x e : State} (fit : Fit L L θ)
    (hn : 0 < N) (hu : L ≤ 2*N) (ht : 0 < t) (hs : 0 < σ) (hσ : 2*t ≤ σ)
    (hk : ‖e.2.2‖ ≤ t) (hl : |t⁻¹*e.2.1| ≤ 800/Real.sqrt N)
    (hm : |e.1| * (Tangent.Radii.radius L L θ 0)^2 ≤ H) (hJ : 4*H < J*σ) :
    ∃ (p : ℝ → State) (l : ℝ) (Z : Coordinates.Kinetic),
      p 0 = x ∧ ‖Z‖ ≤ 1 ∧ cellMassSpeed L L J σ p 0 ∧
      |σ⁻¹*l| ≤ 800/Real.sqrt L ∧ arcDirection p 0 l (σ • Z) = -e := by
  let v := -e
  let p := fun u : ℝ => (x.1 + u*v.1,x.2)
  have he : deriv (fun u => (p u).1) 0 = v.1 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const v.1).const_add x.1).deriv
  refine ⟨p,v.2.1,σ⁻¹ • v.2.2,?_,?_,?_,?_,?_⟩
  · simp [p]
  · rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hs,inv_mul_le_iff₀ hs,mul_one]
    change ‖-e.2.2‖ ≤ σ
    rw [norm_neg]
    linarith only [hk,hσ,ht]
  · rw [cellMassSpeed,he]
    change |σ⁻¹*(-e.1)*(Real.exp (-L))^2| < _
    exact FlatBoard.fixed_mass_speed fit hs (by rw [abs_neg]; exact hm) hJ
  · change |σ⁻¹*(-e.2.1)| ≤ _
    have hL := zero_lt_one.trans fit.positive
    have hh : Real.sqrt L ≤ 2*Real.sqrt N := by
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity,by rw [mul_pow,Real.sq_sqrt hn.le]; linarith only [hu,hn]⟩
    rw [abs_mul,abs_inv,abs_of_pos ht,le_div_iff₀ (Real.sqrt_pos.mpr hn),mul_assoc,
      inv_mul_le_iff₀ ht] at hl
    rw [mul_neg,abs_neg,abs_mul,abs_inv,abs_of_pos hs,le_div_iff₀ (Real.sqrt_pos.mpr hL),
      mul_assoc,inv_mul_le_iff₀ hs]
    linarith only [hl,hσ,mul_le_mul_of_nonneg_left hh (abs_nonneg e.2.1)]
  · rw [arcDirection,he,smul_inv_smul₀ hs.ne']

end Gauge
end Critical.Shield.Method.Vary
