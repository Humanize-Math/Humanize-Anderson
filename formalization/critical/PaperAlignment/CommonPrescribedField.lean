import PaperAlignment.CommonPrescribedDry

/-! Initial-layer differentiation on the full joint sample space. -/
noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPrescribedFieldFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {s₀ : Gauge W φ m B n} {x v : State}
local notation "μ" => Method.supply P
local notation "Input" => ℝ × State × State
open Method
namespace Position
open RollingNoise.Six
open Gauge (Field Scales retain multiplication bare)
variable {w : Input} {θ : ℕ → ℝ} {a b : ℕ → Input} {v₁ : Input}
  {Z : (ℕ → Ω) → Scales n}

private theorem scale_chord (h : Position s₀ w)
    (ha : ∀ n, Position s₀ (a n)) (hb : ∀ n, Position s₀ (b n)) (ch : Chord θ a b w v₁) :
    Chord θ (fun n => ((ha n).indexScale:ℝ)) (fun n => ((hb n).indexScale:ℝ))
      (h.indexScale:ℝ) (v₁.1*Real.exp w.1) := by
  have hh (u : Input) (g : Position s₀ u) : (g.indexScale:ℝ) = Real.exp u.1 := by
    change g.data.i.ε = _
    rw [data,record_scale,neg_neg]
  simp_rw [hh]
  have h₁ : Chord θ (fun n => (a n).1) (fun n => (b n).1) w.1 v₁.1 :=
    ⟨ch.ne,ch.fst.fst_nhds,ch.snd.fst_nhds,ch.vel.fst_nhds⟩
  exact h₁.map (Real.hasStrictDerivAt_exp w.1).hasStrictFDerivAt

private theorem weighted {x y : ℕ → Field} {f d : Field}
    {g k : ℕ → ℝ} {u t : ℝ} (hg : Chord θ g k u t) (hx : Chord θ x y f d) :
    Chord θ (fun n => g n • retain (x n)) (fun n => k n • retain (y n))
      (u • retain f) (t • retain f + u • retain d) := by
  have hy := hx.map retain.hasStrictFDerivAt
  refine ⟨hg.ne,hg.fst.smul hy.fst,hg.snd.smul hy.snd,?_⟩
  apply ((hg.vel.smul hy.fst).add (hg.snd.smul hy.vel)).congr
  intro n
  rw [smul_assoc,smul_comm (k n),← smul_add,sub_smul,smul_sub,sub_add_sub_cancel]

theorem raw_chord (h : Position s₀ w) (hc : Coupled φ (Seed.copy W 0) Z)
    (ha : ∀ n, Position s₀ (a n)) (hb : ∀ n, Position s₀ (b n)) (ch : Chord θ a b w v₁) :
    ∀ᵐ z ∂μ, Chord θ (fun n => (ha n).raw z) (fun n => (hb n).raw z) (h.raw z)
      (h.rawJet v₁ Z z) := by
  have hg : Chord θ (fun n => (a n).2.1.2.1) (fun n => (b n).2.1.2.1)
      w.2.1.2.1 v₁.2.1.2.1 :=
    ⟨ch.ne,ch.fst.snd_nhds.fst_nhds.snd_nhds.fst_nhds,ch.snd.snd_nhds.fst_nhds.snd_nhds.fst_nhds,ch.vel.snd_nhds.fst_nhds.snd_nhds.fst_nhds⟩
  have hp : MeasurePreserving Prod.fst μ (Seed.product P : Measure (ℕ → Ω)) := by
    refine ⟨measurable_fst,?_⟩
    change Measure.map Prod.fst ((Seed.product P : Measure (ℕ → Ω)).prod
      (ProbabilityTheory.gaussianReal 0 1)) = _
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  filter_upwards [hp.quasiMeasurePreserving.ae (hc.chord (scale_chord h ha hb ch))] with z hz
  let c := ContinuousMap.const UnitTorus (constantMode (Seed.copy W 0) z.1 : ℂ)
  let d := ContinuousMap.const UnitTorus (z.2 : ℂ)
  have he : Chord θ (fun k => (ha k).field z) (fun k => (hb k).field z) (h.field z)
      ((v₁.1 * Real.exp w.1) • Z z.1 (h.indexScale,h.indexScale)) := by
    refine ⟨ch.ne,(hz.fst.sub_const c).add_const d,(hz.snd.sub_const c).add_const d,?_⟩
    exact hz.vel.congr fun k => by rw [field,field,field_sub]; rfl
  exact weighted hg he

theorem dry_near (h : Position s₀ w) {z : Space Ω} (hz : h.Dry z)
    (ha : ∀ n, Position s₀ (a n)) (ht : Tendsto a atTop (𝓝 w))
    (hf : Tendsto (fun n => (ha n).raw z) atTop (𝓝 (h.raw z))) :
    ∀ᶠ n in atTop, (ha n).Dry z := by
  have ht' : Tendsto (fun n => B/(ha n).data.i.ε^2) atTop (𝓝 (B/h.data.i.ε^2)) := by
    simp_rw [threshold]
    exact (show Continuous (fun x : Input => B*Real.exp (2*(-x.1))) by fun_prop).continuousAt.tendsto.comp ht
  exact (hf.norm.eventually_lt ht' hz)

theorem initial_chord (h : Position s₀ w) (ha : ∀ n, Position s₀ (a n)) (hb : ∀ n, Position s₀ (b n))
    (ch : Chord θ a b w v₁) {z : Space Ω} (hz : h.Dry z)
    (hf : Chord θ (fun n => (ha n).raw z) (fun n => (hb n).raw z) (h.raw z)
      (h.rawJet v₁ Z z)) :
    Tendsto (fun n => (θ n)⁻¹ • ((ha n).allowed.base.V z-(hb n).allowed.base.V z))
      atTop (𝓝 (h.initialJet v₁ Z z)) := by
  have hm : Tendsto (fun n => (θ n)⁻¹ • ((a n).2.1.1 - (b n).2.1.1)) atTop
      (𝓝 v₁.2.1.1) := ch.vel.snd_nhds.fst_nhds.fst_nhds
  refine ((multiplication.continuous.tendsto _).comp
    ((hm.smul (tendsto_const_nhds (x := (1:Field)))).sub hf.vel)).congr' ?_
  filter_upwards [h.dry_near hz ha ch.fst hf.fst,h.dry_near hz hb ch.snd hf.snd]
    with n h₁ h₂
  rw [Function.comp_apply,(ha n).dry_value h₁,(hb n).dry_value h₂,
    bare,bare,← map_sub,← map_smul,sub_sub_sub_comm,← sub_smul,sub_sub_sub_cancel_right,
    smul_assoc,← smul_sub]

#print axioms initial_chord
end Position
end Critical.Shield.Prescribed
