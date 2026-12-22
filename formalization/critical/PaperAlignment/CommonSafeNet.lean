import PaperAlignment.CommonSafeSite
import Critical.SpatialRestartOrbitNet
import Critical.SpatialRestartOrbitFrostFinal

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSafeONetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}
local notation "τ" => RealAxis.HeatSymbol.time

open Meter.Trace.Growth

variable {C₀ Z₀ θ₁ : ℝ} {d : GridDrop.Rates β C₀ Z₀ θ₁}

variable {f₀ : ℝ}
variable [StandardBorelSpace Ω] [Nonempty Ω] {κ₁ C₁ α₁ β₀ : ℝ}

attribute [local instance] Room.SpanBundle.meas

variable {H C₂ D₂ E : ℝ}

variable {K₀ A₀ P₀ V₀ : ℝ}


open Tangent Tangent.Origin Tangent.Radii Tangent.Match
open scoped ScoreNoise
local notation "Input" => ℝ × State × State

variable {g : Gauge W φ m B M} {Q : (ℕ → Ω) → UnitTorusOperator}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem SafeOrbitSite.factor_small (e : g.SafeOrbitSite b r l y N σ J R C L)
    (hf : Fit N M θ) (hj : J ≤ M) (ho : 800 ≤ M) {u g₀ : ℝ} (hu : 0 < u) (hg : 0 < g₀) :
    |Shot.factor M u g₀ (readingVelocity u g₀ (arcDirection b r l (σ • L)))| ≤ 1 := by
  let v := arcDirection b r l (σ • L)
  let X := readingVelocity u g₀ v
  have he : forward u g₀ X = ((0:ℝ),v,(0:State)) := reading_forward hu hg v
  have hm : M ≤ Real.exp M := by linarith only [Real.add_one_le_exp M]
  have hv := jet_speed hf e.mass e.positive e.unit e.slope (hj.trans hm) (ho.trans hm)
  change |Shot.factor M u g₀ X| ≤ 1
  rw [abs_of_pos (Shot.factor_pos _ _ _ _),Shot.factor,he]
  split
  · exact le_rfl
  refine max_le (by change |(0:ℝ)| ≤ 1;rw [abs_zero];exact zero_le_one) ?_
  rw [div_le_iff₀ (Real.exp_pos _),one_mul]
  exact hv.trans ((mul_le_of_le_one_right (Real.exp_pos _).le e.scale_le_one).trans
    (Real.exp_le_exp.mpr (by linarith only [g.pos])))

local notation "S₀" => radiusTime y
local notation "i₀" => g.grid.firstFace y
local notation "U₀" => g.gridPhase (i₀) (b r)
local notation "k₀" => kinetic (b r)

variable {Γ I : Type} [MeasurableSpace Γ] {n : ℕ}



theorem SafeOrbitSite.net (e : g.SafeOrbitSite b r l y N σ J R C L)
    (w : Room.RawWindow g) (p₀ : g.Shot y) (h : g.Room (-M,b r,0))
    (hr : r ∈ Ioo (0:ℝ) 1) (hs : ∀ t ∈ Icc (0:ℝ) 1, ‖kinetic (b t)‖ ≤ β/1024)
    (ha : ‖a‖ ≤ β/2048) (hd : HasDerivAt (fun t => kinetic (b t)) (σ • L) r)
    (hp : ∀ᵐ z ∂law₀, HasDerivAt (fun u =>
      Meter.reaction (g.gridPhase (i₀) (b u)) (τ (-y)) a z) (Q z) r)
    (d₀ : h.RawMotion n Γ I) (hn : (i₀) ≤ n) (c₀ : ℝ) (hc₀ : |c₀| ≤ 1) :
    let T := Meter.moved (U₀) (τ (-y)) a Q (k₀)
    let d' := d₀.scaled (-c₀) (by rwa [abs_neg])
    let Y := T + Shot.MotionData.charge (U:=d'.response (i₀))
      (Meter.reaction (U₀) (τ (-y)) (k₀))
    (∀ᵐ z ∂(law₀).restrict (h.safe (i₀)), Y z =
      Shot.responseForm (h.contact p₀.bound p₀.arc) z (arcDirection b r l (σ • L))
        (h.correctedJet (d₀.response (i₀)) c₀ (i₀) (0,arcDirection b r l (σ • L),0) z)) ∧
    (∀ ht : 0 < (S₀)/512, Meter.BaseMotion W ht Y (Real.sqrt (S₀)) ((S₀)^2*σ) N ξ C₁ α₁ →
      Nonempty (Room.OrbitBundle g (i₀) (b r) (τ (-y)) (k₀) T N ξ σ C₁ α₁)) := by
  have he := Ioo_subset_Icc_self hr
  have hx := hs _ he
  have hg := (p₀.gap_prefix g e.safe.toInside hx hx).origin
  have hu : ∀ᶠ u in 𝓝 r, u ∈ Icc (0:ℝ) 1 := Icc_mem_nhds hr.1 hr.2
  have h₀ := hu.mono fun u h => (p₀.gap_prefix g (e.regular.domain u h) (hs u h)
    (ha.trans (by linarith only [q.beta]) : ‖a‖ ≤ β/1024)).origin
  have heq : τ (-y) = (S₀) := by rw [RealAxis.HeatSymbol.time,neg_neg]; rfl
  rw [heq] at h₀ hp hg ⊢
  intro T d' Y
  constructor
  · exact h.scaled_form p₀ d₀ c₀ hc₀ e.free.around (e.regular.arc_direction hd) h₀ hp hg
  intro ht hbase
  exact Room.OrbitBundle.of_net (Y:=T) h d' hn p₀.bound w.1 (w.2 h n _ p₀.bound) hbase

end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSafeOFrostFinalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2100000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}
local notation "τ" => RealAxis.HeatSymbol.time

open Meter.Trace.Growth

variable {C₀ Z₀ θ₁ : ℝ} {d : GridDrop.Rates β C₀ Z₀ θ₁}

variable {f₀ : ℝ}
variable [StandardBorelSpace Ω] [Nonempty Ω] {κ₁ C₁ α₁ β₀ : ℝ}

attribute [local instance] Room.SpanBundle.meas

variable {H C₂ D₂ E : ℝ}

variable {K₀ A₀ P₀ V₀ : ℝ}


open Tangent Tangent.Origin Tangent.Radii Tangent.Match
open scoped ScoreNoise
local notation "Input" => ℝ × State × State

variable {g : Gauge W φ m B M} {Q : (ℕ → Ω) → UnitTorusOperator}


open Tangent.Cylindrical Channel Tangent.Cylindrical.Local
open Tangent.Even Tangent.Even.Pieces
open Meter.Drop Trajectory.FirstContact.Outer.Residual
open Lifts (MatrixData)

variable {C₃ η₃ δ₃ κ₃ L₃ c₃ D₃ ρ : ℝ} {D' η : ℝ}
local notation "S₀" => radiusTime y
local notation "i₀" => g.grid.firstFace y
local notation "U₀" => g.gridPhase (i₀) (b r)
local notation "k₀" => kinetic (b r)
local notation "last" => g.grid.firstFace (-β*M)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "e₀" => arcDirection b r l (σ • L)

theorem SafeOrbitSite.frost_bundle (e : g.SafeOrbitSite b r l y N σ J R C L)
    (w : Room.RawWindow g) (p₀ : g.Shot y) (h : g.Room (-M,b r,0))
    (hr : r ∈ Ioo (0:ℝ) 1) (hs : ∀ t ∈ Icc (0:ℝ) 1, ‖kinetic (b t)‖ ≤ β/1024)
    (ha : ‖a‖ ≤ β/2048) (hd : HasDerivAt (fun t => kinetic (b t)) (σ • L) r)
    (hp : ∀ᵐ z ∂law₀, HasDerivAt (fun u =>
      Meter.reaction (g.gridPhase (i₀) (b u)) (τ (-y)) a z) (Q z) r)
    (q₀ : Meter.KernelReader W Q)
    (pb : FlatBoard h θ D₀) (k : ℕ) (X : Column) (c₀ : ℝ) (hc₀ : |c₀| ≤ σ)
    (hf : pb.FrostSafe k X (0,e₀,0) c₀ N σ ξ ρ D₃ p₀)
    (hl : pb.FrostLong k X (0,e₀,0) c₀ σ D₃ p₀)
    (hM : annularGain M 128 ≤ Real.exp (13*M))
    (hscale : FlatBoard.FrostScale N M ξ ρ θ)
    (ht : radiusTime y ≤ 1) (htest : h.FrostPulseTest p₀.bound p₀.arc C₃ δ₃)
    (hδ : 0 < δ₃) (hC : 3*C₃^2 ≤ Real.exp M) (hL : L₃ ≤ Real.exp M)
    (hD : 8 ≤ D₃) (hc : 0 < c₃) (hκ : 2*c₃ ≤ κ₃)
    (hδ₀ : 2*c₃ ≤ δ₃/4) (hU : 8*historyExponent m+500 ≤ c₃*D₃)
    (hreplay : ∀ᵐ z ∂law₀, ∀ (hp : 0 < (S₀)/512) (p : Cubic.Warm.Ends),
       ‖physicalHeatSmoothedKernel hp (Meter.moved (U₀) (τ (-y)) a Q (k₀) z) p‖ ≤
       L₃*(Real.exp (historyExponent m*M)*Real.exp (2*M)^6)^8/(S₀) *
         Real.exp (-(κ₃*(dist p.1 p.2/Real.exp y)))*σ)
    (hα : 0 < α₁) (ha₁ : 128*α₁*N^(ξ/100000) ≤ 1) (hρ : 256*α₁ ≤ ρ)
    (hd₁ : α₁*D₃ ≤ 1) (ha₁' : 128*α₁ ≤ c₃) (hC₁ : 2 ≤ C₁) :
    Nonempty (Room.OrbitBundle g (i₀) (b r) (τ (-y)) (k₀)
      (Meter.moved (U₀) (τ (-y)) a Q (k₀)) N ξ σ C₁ α₁) := by
  let d₀ := pb.terminalMotion k X
  have hh := hc₀.trans e.scale_le_one
  let d' := d₀.scaled (-c₀) (by rwa [abs_neg])
  have hy : y < -β*M := e.stop.trans_lt (by linarith only [mul_pos q.beta g.pos])
  have he := final_radius (g.sample 0)
  have he' : g.grid.logPoint g.grid.k = -β*M := he
  have hu : (i₀) < g.grid.k := by
    by_contra! hle
    exact (not_le.mpr hy) (he'.ge.trans ((g.grid.logPoint_mono hle).trans p₀.arc.1))
  have hk : (i₀) ≤ (last) := g.grid.first_le (hy.le.trans
    ((g.grid.first_spec ((g.grid.logPoint_mono (Nat.zero_le g.grid.k)).trans_eq he') he'.ge).2.2))
  obtain ⟨hsafe,hend⟩ := e.net w p₀ h hr hs ha hd hp d₀ hk c₀ hh
  have hτ : τ (-y) = (S₀) := by rw [RealAxis.HeatSymbol.time,neg_neg];rfl
  have h₀ : 0 < (S₀)/512 := div_pos (Alarm.Mass.pos y) (by norm_num)
  apply hend h₀
  rw [hτ] at hsafe hreplay ⊢
  let T := Meter.moved (U₀) (S₀) a Q (k₀)
  let Y := T + Shot.MotionData.charge (U:=d'.response (i₀)) (Meter.reaction (U₀) (S₀) (k₀))
  have hy' : -M ≤ y := by linarith only [e.start,g.pos]
  have hb : (law₀).real (h.safe (i₀))ᶜ ≤ Real.exp (-(32*(historyExponent m+511)*M)) :=
    (e.free.rare p₀ hy.le h).trans (Real.exp_le_exp.mpr
      (by linarith only [g.pos,mul_le_mul_of_nonneg_right (crudePrice_history m) g.pos.le]))
  obtain ⟨hm,heq⟩ := h.frost_charge p₀ w e.safe.toInside (hs _ (Ioo_subset_Icc_self hr)) d' hk q₀ a
  obtain ⟨hu₁,hu₂⟩ := pb.response_frost k X hu w hM c₀ hc₀ hh
  have hx := Room.FrostPulseTest.spatial (hj:=hu) (ht:=p₀.arc) (Y:=Y) (T:=T) htest hδ
    e.positive.le hC hL hy' h₀ hu₁ hu₂ heq hm hb hD hc hκ hδ₀ hU
    (hreplay.mono fun z hz => hz h₀)
  have hfinal := FlatBoard.frost_assembled (Y:=Y) (c:=c₃) p₀ h₀ e.positive.le ht hf hsafe hx hl
  exact hfinal.motion hscale hy' e.positive.le hc hα ha₁ hρ hd₁ ha₁' hC₁

end Gauge
end Critical.Shield.Method.Vary
end
