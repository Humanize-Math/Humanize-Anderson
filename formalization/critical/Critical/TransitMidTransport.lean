import Critical.TransitMidCost
import Critical.TransitMidSquare
import Critical.AnnulusTransport
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitMidTransportInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {i j : ℕ}
open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}


namespace Gauge
variable {w u v : Input} {θ : ℕ → ℝ} {a b : ℕ → Input}
  {s : Gauge W φ m B A}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Tangent Seed.View
namespace Shot

variable (p : s.Shot (-Critical.Budget.a*Z)) (h : s.Room w)
  {f : Fourier → ℝ} {D X : ℝ} {U : (ℕ → Ω) → Operator}
local notation "c₀" => h.contact p.bound p.arc
local notation "j₀" => s.grid.firstFace (-Critical.Budget.a*Z)
local notation "E₀" => h.safe (j₀)
local notation "τ₀" => Lens.dampRate Z



theorem mid_points (hl : s.MidSetup X Z) (hf : Controlled A f)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hv : ‖v‖ ≤ Real.exp (8*A))
    (hbad : (ν₀).real (E₀)ᶜ ≤ Real.exp (-(crudePrice m+2)*A))
    (data : MotionData s U)
    (hc : data.Read (p.stillObserved τ₀ f w) (p.stillGradient h τ₀ f))
    (hp : p.Points h v U D) (hd : 0 ≤ D) :
    |p.signedStill h v f| ≤ D * stillPrice β τ₀ / (c₀).S^3 + Real.exp (-A) := by
  let d := h.jet v s.surface j₀
  let F := p.stillJet τ₀ f h v d
  have he := h.safe_meas p.bound
  have hg : ∀ᵐ z ∂(ν₀).restrict (E₀), h.good j₀ z :=
    (ae_restrict_mem he).mono fun _ hz => h.safe_good hz
  have hD := path_differential v hw s.surface_coupled p.bound hg
  have hF : IntegrableOn F (E₀) ν₀ :=
    ((mid_secants hl p hf hw hv le_rfl).slope
      (p.regular_still (σ := τ₀) (Real.exp_pos _) hf hw hD)).1
  have ho := hp.oscillation hw
  obtain ⟨ha,hb⟩ := hc.cancel
  apply signed_cancellation he hbad ha hb hc.integrable hc.bound hF ho.1 (c₀).positive
    (stillPrice_nonneg _ _) hd _ ho.2
  exact .of_forall fun z => by
    change _ * (p.stillJet τ₀ f h v d z + p.stillGradient h τ₀ f z (U z))^2 ≤ _
    rw [p.still_pair h v d U]
    exact p.energy_still h (σ := τ₀) (Real.exp_pos _) hf v (d+U) z


theorem FixedTransport.mid_read {p : s.Shot y} {h : s.Room w} (ht : p.FixedTransport h U)
    (hA : transportStart β ≤ A) (hy : -A ≤ y) (hZ : Z ≤ A) :
    ∃ d : MotionData s U, ∀ {f : Fourier → ℝ}, Controlled A f →
      d.Read (p.stillObserved (Lens.dampRate Z) f w) (p.stillGradient h (Lens.dampRate Z) f) := by
  obtain ⟨d,a,hk,he⟩ := ht
  refine ⟨d,fun {_} hf => p.still_reduced h a he (Real.exp_pos _) hf ?_⟩
  rw [p.scan_time h]
  exact (mul_le_mul_of_nonneg_right (fixed_price hA hy hZ) (Real.exp_pos _).le).trans hk

def MidMotion {Y : ℝ} (p : s.Shot Y) (h : s.Room w) (v : Input) : Prop :=
  ∃ (U : (ℕ → Ω) → Operator) (D : ℝ), p.FixedTransport h U ∧ p.Points h v U D ∧
    0 ≤ D ∧ D ≤ Real.exp (-(8000000*β)*A)

theorem MidMotion.pinned {p : s.Shot (-Critical.Budget.a*midway β A)} {h : s.Room w}
    (ht : p.MidMotion h v) (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hl : s.MidSetup X (midway β A)) (hv : ‖v‖ ≤ Real.exp (8*A))
    (hbad : (ν₀).real (h.safe (s.grid.firstFace (-Critical.Budget.a*midway β A)))ᶜ ≤
      Real.exp (-(crudePrice m+2)*A))
    (hA : transportStart β ≤ A) (hn : midCap β ≤ β*A)
    (hf : Controlled A f) :
    |p.signedStill h v f| ≤ Real.exp (-(β/20)*A) := by
  obtain ⟨U,D,hm,hp,hd,hD⟩ := ht
  obtain ⟨d,hread⟩ := hm.mid_read hA hl.middle.interval.1 hl.middle.low
  have he := p.mid_points h hl hf hw hv hbad d (hread hf) hp hd
  exact he.trans (mid_damped_price q.beta (by linarith only [q.short])
    ((le_max_left _ _).trans hA) hn hD)

theorem MidMotion.scalar {p : s.Shot y} {h : s.Room w}
    (ht : p.MidMotion h v) (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hbad : (ν₀).real (h.safe (s.grid.firstFace y))ᶜ ≤ Real.exp (-(crudePrice m+2)*A))
    (hA : transportStart β ≤ A) (hn : midCap β ≤ β*A) (hy : -2*β*A ≤ y)
    (hu : 2*β ≤ 1) :
    |p.signed h v| ≤ Real.exp (-(β/20)*A) := by
  obtain ⟨U,D,hm,hp,hd,hD⟩ := ht
  have he : -A ≤ y := by linarith only [hy,mul_le_mul_of_nonneg_right hu s.pos.le]
  obtain ⟨H,Γ,I,gi,si,ci,mi,ρ,ri,b,T,rfl,hz,hi,hq⟩ := hm.annular hA he
  have hh := p.signed_motion h hw hbad b hz hi hq hd (hp.oscillation hw)
  exact hh.trans (mid_scalar_price q.beta (by linarith only [hu])
    ((le_max_left _ _).trans hA) hn hy hD)

end Shot
end Gauge
end Critical.Shield.Method.Vary
