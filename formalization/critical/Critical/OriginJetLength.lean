import Critical.OriginJetIntegral
import Critical.OriginInitial

/-! Initial kinetic readings in the logarithmic cutoff direction.
The error is estimated on exactly the ten matrix directions. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originWaveEndInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge



open TwoLoop.Return.Difference RollingNoise.Six
local notation "I" => Grid 4
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

theorem length_remainder (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ)
    (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} (s : Gauge W φ m B A) {w : Input}
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (p : Fit N A θ),
    w ∈ Plate β J A →
    let j := s.grid.firstFace (Real.log (Tangent.Radii.radius N A θ 0))
    let h := hw.self_of_nhds
    h.Activation j (Real.exp (-β*A)) → (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-A) →
    ‖Match.project (s.initialSpectrum p hu hw (1,0,0,0) - initialMode φ w N A θ 0)‖ ≤
      root N ^ (-104:ℤ) := by
  obtain ⟨d⟩ := jet_split φ
  filter_upwards [Room.wave_averaged W φ d.up m B J q.beta,
    Room.wave_averaged W φ d.down m B J q.beta,
    Room.jetBill_averaged W φ d.up m B J q.beta,
    Room.jetBill_averaged W φ d.down m B J q.beta,
    Shot.small_radii φ,eventual_modes φ,
    grows.eventually (eventually_ge_atTop (2*(d.a+d.b)))]
    with N he he' h₁ h₂ hS hT hd
  intro A θ s w hw p hp j h ha hv
  let σ := Tangent.Radii.radius N A θ 0
  let t := Real.log σ
  let r : s.Shot t := s.scheduled p hu (Nat.zero_le _)
  let a := h.contact r.bound r.arc
  have hs : 0 < σ := p.pos (Nat.zero_le _)
  have ht : a.S = σ^2 := by
    change Real.exp (-(-Real.log σ))^2 = _
    rw [neg_neg,Real.exp_log hs]
  have hj : j < s.grid.k := Shot.initial_index p hu s
  obtain ⟨hl,hm,-⟩ := hS p
  have hh : s.grid.t j ≤ σ^2 := (s.grid.onArc hj.le r.arc).before.trans_eq ht
  have hn := zero_lt_one.trans p.positive
  obtain ⟨h₀,h₀'⟩ := Plate.limits hp s.pos.le
  have hi : Real.exp (-(A+2)) < h.data.i.ε := by
    rw [Room.data,record_scale,Real.exp_lt_exp]
    linarith only [h₀']
  have hz : h.data.G = G w.2.1 := (values h.pos w.2.1 h.inside).2.2
  have hQ : matrixCube h.data.G (2/Real.sqrt N) := by
    rw [hz]
    apply Trajectory.Body.cube
    exact hp.2.2.small.trans ((one_div_le_one_div_of_le (Real.sqrt_pos.mpr hn)
      (Real.sqrt_le_sqrt (p.low.trans h₀))).trans
      (div_le_div_of_nonneg_right one_le_two (Real.sqrt_nonneg _)))
  have hM (g : ℝ) : ModesAt φ h.data.i.ε a.S h.data.G g 0 := by
    rw [Room.data,record_scale]
    exact hT (p.low.trans h₀) a.positive hQ
  let g := w.2.1.2.1
  have hm' (k : I) :
      g^2 * mode φ h.data.i.ε a.S h.data.G 1 0 k = initialMode φ w N A θ 0 k := by
    have hu := ((hM 1).deriv k).const_mul (g^2)
    have hv := (hM g).deriv k
    simp only [one_pow,mul_zero,add_zero,one_mul] at hu hv
    have heq := hu.unique hv
    rw [heq,initialMode,hz,ht]
    rw [Room.data,record_scale,neg_neg]
  refine project_small fun k hk => ?_
  have hd' := r.length_price h d hw hj hi hs hl hm ht k hk
    (he h hp p hj r.arc ha hv ht k hk) (he' h hp p hj r.arc ha hv ht k hk)
    (h₁ h hp p j hj hh hl ha) (h₂ h hp p j hj hh hl ha)
  have hp' := r.length_mean h hw hi (hM 1) σ k hd'
  change |2*(_ - g^2 * mode φ h.data.i.ε a.S h.data.G 1 0 0) -
    (_ - g^2 * mode φ h.data.i.ε a.S h.data.G 1 0 k) -
    (_ - g^2 * mode φ h.data.i.ε a.S h.data.G 1 0 (-k))| ≤ _ at hp'
  rw [hm',hm',hm'] at hp'
  refine hp'.trans ?_
  have hx : 0 < root N := Real.rpow_pos_of_pos hn _
  apply (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ root N^(-105:ℤ))).trans
  rw [mul_comm,← zpow_add_one₀ hx.ne']
  exact le_rfl

end Gauge
end Critical.Shield.Method.Vary
