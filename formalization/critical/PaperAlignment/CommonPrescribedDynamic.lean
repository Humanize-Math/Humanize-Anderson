import PaperAlignment.CommonPrescribedLevel
import PaperAlignment.CommonPrescribedTangent
import PaperAlignment.CommonPrescribedField

/-! The derivative of the true clipped strip through the last
decision, on samples where clipping and the nonsmooth branch are
inactive. The standard Gaussian component is kept throughout. -/
noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPrescribedDynamicFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local notation "Input" => ℝ × State × State
open Method
open RollingNoise.Six

namespace Plane
variable {w : Input} {hₐ : matrixCube Gₐ (1/8)} (r : Plane a hₐ w)

def Safe (j : ℕ) (z : Space Ω) : Prop := r.toPosition.Dry z ∧ ∀ k < j, r.Clean k z

def jet (j : ℕ) (d : Input) (Z : (ℕ → Ω) → Gauge.Scales n) (z : Space Ω) :=
  r.velocity d z (r.toPosition.initialJet d Z z) j

theorem directional (j : ℕ) (hj : j ≤ a.grid.k) {Z : (ℕ → Ω) → Gauge.Scales n}
    (hc : Coupled φ (Seed.copy W 0) Z)
    {u : ℕ → Input} {t : ℕ → ℝ} {d : Input}
    (b : ∀ k, Plane a hₐ (u k))
    (ch : Chord t u (fun _ => w) w d) (ht : Tendsto t atTop (𝓝 0)) :
    ∀ᵐ z ∂μ, r.Safe j z →
      Tendsto (fun k => (t k)⁻¹ • ((b k).phase j z - r.phase j z)) atTop
        (𝓝 (r.jet j d Z z)) := by
  let c := fun k => (b k).toPosition
  let l := fun _ : ℕ => r.toPosition
  filter_upwards [r.toPosition.raw_chord hc c l ch] with z h
  intro hz
  have he := r.toPosition.initial_chord c l ch hz.1 h
  have he' : Tendsto (fun k => (t k)⁻¹ • ((b k).phase 0 z-r.phase 0 z)) atTop
      (𝓝 (r.toPosition.initialJet d Z z)) := he
  have hx : Tendsto (fun k => (b k).phase 0 z) atTop (𝓝 (r.phase 0 z)) := by
    have hu := (ht.smul he').add_const (r.phase 0 z)
    rw [zero_smul,zero_add] at hu
    apply hu.congr'
    filter_upwards [ch.ne] with k hk
    rw [smul_inv_smul₀ hk,sub_add_cancel]
  exact (r.velocity_chord z b (fun _ => r) ch ⟨ch.ne,hx,tendsto_const_nhds,he'⟩ hj hz.2).vel

end Plane

namespace Interior
variable (h : Interior a L x) (v : State) (hl : 1 < L) (hu : L < n+2)
  (hₐ : matrixCube Gₐ (1/8)) {j : ℕ} (hj : j ≤ a.grid.k) (hs : -s ∈ a.grid.arc j)

def plane : Plane a hₐ (input L x) := ⟨h.origin hl hu⟩

theorem differential {Z : (ℕ → Ω) → Gauge.Scales n} (hc : Coupled φ (Seed.copy W 0) Z)
    {u : ℕ → ℝ} (ht : Tendsto u atTop (𝓝[≠] (0:ℝ))) :
    let r := h.plane hl hu hₐ
    let F := h.path hₐ hj hs v
    ∀ᵐ z ∂μ, r.Safe j z →
      Tendsto (fun k => (u k)⁻¹ • ((F (u k)).bare.V z - (F 0).bare.V z)) atTop
        (𝓝 (r.jet j (direction x v) Z z)) := by
  intro r F
  have ht' := ht.mono_right nhdsWithin_le_nhds
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht'.eventually ((h.positions v hl hu).and (h.open_ray v)))
  let l (k : ℕ) := k+N
  have hl' : Tendsto l atTop atTop := tendsto_add_atTop_nat N
  let b (k : ℕ) : Plane a hₐ (ray L x v (u (l k))) := ⟨(hN (l k) (Nat.le_add_left _ _)).1⟩
  have he (k : ℕ) (z : Space Ω) : (F (u (l k))).bare.V z = (b k).phase j z := by
    have hg := (hN (l k) (Nat.le_add_left _ _)).2
    unfold F Plane.phase Plane.stage
    rw [h.path_of_allowed hₐ hj hs _ hg.allowed,
      (b k).toPosition.identify hg.allowed (neg_neg _) rfl hₐ]
    rfl
  have he₀ (z : Space Ω) : (F 0).bare.V z = r.phase j z := by
    unfold F Plane.phase Plane.stage
    rw [h.path_zero,r.toPosition.identify h.allowed (neg_neg _) rfl hₐ]
    rfl
  filter_upwards [r.directional j hj hc b (h.chord v (ht.comp hl')) (ht'.comp hl')] with z hz
  intro hg
  apply (tendsto_add_atTop_iff_nat N).mp
  apply (hz hg).congr
  intro k
  change _ = (u (l k))⁻¹ • ((F (u (l k))).bare.V z - (F 0).bare.V z)
  rw [he,he₀]

#print axioms differential
end Interior
end Critical.Shield.Prescribed
