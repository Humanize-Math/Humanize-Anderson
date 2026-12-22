import PaperAlignment.CommonPhiRestore

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiRawFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {s₀ : Gauge W φ m B n} {x v : State}
local notation "μ" => (Seed.product P : Measure (ℕ → Ω))
local notation "Input" => ℝ × State × State
open Method
namespace Position
open RollingNoise.Six
open Gauge (Field Scales retain multiplication bare)
variable {w : Input} {θ : ℕ → ℝ} {a b : ℕ → Input} {v₁ : Input}
  {Z : (ℕ → Ω) → Scales n}
open private scale_chord from PaperAlignment.CommonPrescribedField

private theorem weight_restored {x y : ℕ → Field} {f d : Field}
    {g k : ℕ → ℝ} {u t : ℝ} (hg : Chord θ g k u t) (hx : Chord θ x y f d) :
    Chord θ (fun n => g n • retain (x n)) (fun n => k n • retain (y n))
      (u • retain f) (t • retain f + u • retain d) := by
  have hy := hx.map retain.hasStrictFDerivAt
  refine ⟨hg.ne,hg.fst.smul hy.fst,hg.snd.smul hy.snd,?_⟩
  apply ((hg.vel.smul hy.fst).add (hg.snd.smul hy.vel)).congr
  intro n
  rw [smul_assoc,smul_comm (k n),← smul_add,sub_smul,smul_sub,sub_add_sub_cancel]

theorem restored_chord (h : Position s₀ w) (hc : Coupled φ (Seed.copy W 0) Z)
    (ha : ∀ n, Position s₀ (a n)) (hb : ∀ n, Position s₀ (b n)) (ch : Chord θ a b w v₁) :
    ∀ᵐ u ∂μ, let z := restore W u; Chord θ (fun n => (ha n).raw z) (fun n => (hb n).raw z) (h.raw z)
      (h.rawJet v₁ Z z) := by
  have hg : Chord θ (fun n => (a n).2.1.2.1) (fun n => (b n).2.1.2.1)
      w.2.1.2.1 v₁.2.1.2.1 :=
    ⟨ch.ne,ch.fst.snd_nhds.fst_nhds.snd_nhds.fst_nhds,ch.snd.snd_nhds.fst_nhds.snd_nhds.fst_nhds,ch.vel.snd_nhds.fst_nhds.snd_nhds.fst_nhds⟩
  filter_upwards [hc.chord (scale_chord h ha hb ch)] with u hz
  let z := restore W u
  let c := ContinuousMap.const UnitTorus (constantMode (Seed.copy W 0) z.1 : ℂ)
  let d := ContinuousMap.const UnitTorus (z.2 : ℂ)
  have he : Chord θ (fun k => (ha k).field z) (fun k => (hb k).field z) (h.field z)
      ((v₁.1 * Real.exp w.1) • Z z.1 (h.indexScale,h.indexScale)) := by
    refine ⟨ch.ne,(hz.fst.sub_const c).add_const d,(hz.snd.sub_const c).add_const d,?_⟩
    exact hz.vel.congr fun k => by rw [field,field,field_sub]; rfl
  exact weight_restored hg he

end Position
end Critical.Shield.Prescribed

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiRawDiffFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}
local notation "μ" => (Seed.product P : Measure (ℕ → Ω))
local notation "Input" => ℝ × State × State
open Method
open RollingNoise.Six

namespace PhiPlane
variable {w : Input} {hₐ : matrixCube Gₐ (1/8)} (r : PhiPlane a hₐ w)

theorem restored_directional (j : ℕ) (hj : j ≤ a.grid.k) {Z : (ℕ → Ω) → Gauge.Scales n}
    (hc : Coupled φ (Seed.copy W 0) Z)
    {u : ℕ → Input} {t : ℕ → ℝ} {d : Input}
    (b : ∀ k, PhiPlane a hₐ (u k))
    (ch : Chord t u (fun _ => w) w d) (ht : Tendsto t atTop (𝓝 0)) :
    ∀ᵐ y ∂μ, let z := restore W y; r.Safe j z →
      Tendsto (fun k => (t k)⁻¹ • ((b k).phase j z - r.phase j z)) atTop
        (𝓝 (r.jet j d Z z)) := by
  let c := fun k => (b k).toPosition
  let l := fun _ : ℕ => r.toPosition
  filter_upwards [r.toPosition.restored_chord hc c l ch] with y h
  intro z hz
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

end PhiPlane

namespace Interior
variable (h : Interior a L x) (v : State) (hl : 1 < L) (hu : L < n+2)
  (hₐ : matrixCube Gₐ (1/8)) {j : ℕ} (hj : j ≤ a.grid.k) (hs : -s ∈ a.grid.arc j)


theorem phiRestoredDifferential {Z : (ℕ → Ω) → Gauge.Scales n} (hc : Coupled φ (Seed.copy W 0) Z)
    {u : ℕ → ℝ} (ht : Tendsto u atTop (𝓝[≠] (0:ℝ))) :
    let r := h.phiPlane hl hu hₐ
    let F := h.phiPath hₐ hj hs v
    ∀ᵐ y ∂μ, let z := restore W y; r.Safe j z →
      Tendsto (fun k => (u k)⁻¹ • ((F (u k)).bare.V z - (F 0).bare.V z)) atTop
        (𝓝 (r.jet j (direction x v) Z z)) := by
  intro r F
  have ht' := ht.mono_right nhdsWithin_le_nhds
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht'.eventually ((h.positions v hl hu).and (h.open_ray v)))
  let l (k : ℕ) := k+N
  have hl' : Tendsto l atTop atTop := tendsto_add_atTop_nat N
  let b (k : ℕ) : PhiPlane a hₐ (ray L x v (u (l k))) := ⟨(hN (l k) (Nat.le_add_left _ _)).1⟩
  have he (k : ℕ) (z : Space Ω) : (F (u (l k))).bare.V z = (b k).phase j z := by
    have hg := (hN (l k) (Nat.le_add_left _ _)).2
    unfold F PhiPlane.phase PhiPlane.stage
    rw [h.phiPathOfAllowed hₐ hj hs _ hg.allowed,
      (b k).toPosition.phiIdentify hg.allowed (neg_neg _) rfl hₐ]
    rfl
  have he₀ (z : Space Ω) : (F 0).bare.V z = r.phase j z := by
    unfold F PhiPlane.phase PhiPlane.stage
    rw [h.phiPathZero,r.toPosition.phiIdentify h.allowed (neg_neg _) rfl hₐ]
    rfl
  filter_upwards [r.restored_directional j hj hc b (h.chord v (ht.comp hl')) (ht'.comp hl')] with y hz
  intro z hg
  apply (tendsto_add_atTop_iff_nat N).mp
  apply (hz hg).congr
  intro k
  change _ = (u (l k))⁻¹ • ((F (u (l k))).bare.V z - (F 0).bare.V z)
  rw [he,he₀]

#print axioms phiRestoredDifferential
end Interior
end Critical.Shield.Prescribed
