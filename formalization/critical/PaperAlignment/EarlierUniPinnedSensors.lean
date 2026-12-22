import PaperAlignment.EarlierUniPinnedColumns

/-! Decision and probe estimates on a fixed raw noise fiber. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniPinnedSensorsUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 5600000
set_option Elab.async false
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
open Alarm.Selection Alarm.OffBall
local notation "obs" => s.grid.firstFace y
def PinnedWindow (E : Set (ℕ → Ω)) (D G L α K F : ℝ) :=
  ∀ (x : UnitTorus) {U : ℝ}, D*Real.exp y ≤ U →
    ∀ᶠ p in Room.pinned W (testing U x),
    p.1 ∉ E → p.2 ∉ E →
    p.1 ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
    p.2 ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
    ∀ j, ∀ hj : j < s.grid.firstFace y, ∀ u : UnitTorus, dist u x ≤ U/2 →
      let ξ := Room.focusedExponent m
      d.room.self_of_nhds.SensorPair (hj.trans_le e.bound) p.1 p.2 u K A F
        (Real.exp (-ξ*A)) G L (earlierRateScale α ξ A (U/4/Real.exp y))

theorem SensorSetup.pinned_rate_physical {u : ℝ} (g : SensorSetup W φ m B K u)
    (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000) :
    ∃ D G L α : ℝ, 1 ≤ D ∧ 1 ≤ G ∧ 1 ≤ L ∧ 0 < α ∧
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop,
    ∀ {A θ C M : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M), Regime C N θ → Trajectory.Body.Safe β (2*J) A x →
      Through (s.sample x) P (-β*A) (2*R) →
      ∃ (E : Set (ℕ → Ω)) (F : ℝ), MeasurableSet E ∧
        (ν₀).real E ≤ 3 * Real.exp (-(5*(plateDepth (frozenExponent q m.H K)).val)*A) ∧
        ∀ {k : ℕ}, k < Tangent.Radii.count N A θ → ∀ {y : ℝ},
        Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
        ∀ e : s.Shot y, d.PinnedWindow e E D G L α K F := by
  obtain ⟨D,G,L,α,hD,hG,hL,hα,hr⟩ := pinned_rate_layers W φ m B family g
  let D₀ := max (4*D) (8*(φ.radius+m.d.φ.radius))
  refine ⟨D₀,G,L,α,(show 1 ≤ 4*D by linarith only [hD]).trans (le_max_left _ _),hG,hL,hα,?_⟩
  obtain ⟨hc,_⟩ := Room.power_inputs W φ m hB family
    (ζ₀:=plateDepth (frozenExponent q m.H K)) g.spatial_plus hT hh hδ hβ
  have hK : sensorWidth W φ m B K ≤ m.C := (le_max_right _ _).trans g.width
  have hs : DecisionJets W φ m B := sensor_jets W φ m B
  have hfixed := Room.charged_horizon W φ m hB family K hc hT hh hδ hβ hs hK g.localized
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  filter_upwards [ht.eventually hfixed] with R hf
  filter_upwards [ht.eventually hf] with J hf
  obtain ⟨n,γ,c,C,hγ,hc,hC,hf⟩ := hf
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 (hr.and hf)
  filter_upwards [eventually_ge_atTop N₀] with N hn
  intro A θ C' M x s d h hx hrun
  obtain ⟨hr,hf⟩ := hN₀ A (hn.trans d.fit.low)
  let t := Tangent.Radii.count N A θ
  let a := s.scheduled d.fit d.small (le_refl t)
  let h₀' := d.room.self_of_nhds
  have ht' : s.grid.logPoint (level s N θ t) < -β*A :=
    a.arc.1.trans_lt ((d.radius_upper (le_refl t)).trans_lt
      (by linarith only [mul_le_mul_of_nonneg_right hβ s.pos.le,s.pos]))
  obtain ⟨E,hE,hp,hgood⟩ := hf h₀' a.bound ht' hx hrun
  refine ⟨E,Real.exp (saving γ n*A),hE,hp,?_⟩
  intro k hk y hl hu e b U hU
  have he := (d.earlier_shot_horizon e hβ hk hl hu).2.2
  have hkt := (d.shot_between hk hl hu).2.2.trans (d.level_le (le_refl t) hk h)
  have hw := (d.earlier_board_strength hx).1
  have ht₀ := (s.grid.onArc e.bound e.arc).before
  change s.grid.t (s.grid.firstFace y) ≤ RealAxis.HeatSymbol.time (-y) at ht₀
  rw [RealAxis.HeatSymbol.time,neg_neg] at ht₀
  have heq : Real.sqrt ((Real.exp y)^2) = Real.exp y := Real.sqrt_sq (Real.exp_pos _).le
  have h₀₁ := ((d.fit.site_le h (Nat.zero_le k) hk.le).trans hl).trans_eq heq.symm
  have h₁ := d.tiny_padding hw he le_rfl h₀₁ ht₀
  rw [heq] at h₁
  have h₂ : D*Real.exp y ≤ U/4 := by
    linarith only [mul_le_mul_of_nonneg_right (show 4*D ≤ D₀ from le_max_left _ _) (Real.exp_pos y).le,hU]
  have h₃ : 3*(U/4) + m.padding φ h₀'.data.i s.grid (s.grid.firstFace y) ≤ U := by
    unfold h₀'
    linarith only [h₁,hU,mul_le_mul_of_nonneg_right
      (show 8*(φ.radius+m.d.φ.radius) ≤ D₀ from le_max_right _ _) (Real.exp_pos y).le]
  have hbase := hr h₀' he (neg_neg A).ge (x:=b) (Real.exp_pos y)
    ((Real.sqrt_le_sqrt ht₀).trans_eq heq) h₂ h₃
  have hξ : 22 ≤ max 0 (historyExponent m+22) :=
    (le_add_of_nonneg_left (historyExponent_nonneg m)).trans (le_max_right _ _)
  filter_upwards [hbase] with p hp h₁' h₂' hz hz' j hj v hv
  exact hp a.bound hkt hξ (hgood p.1 h₁') (hgood p.2 h₂') hz hz' j hj v (by linarith only [hv])

theorem pinned_near_inputs {τ : ℝ} (hτ : 0 < τ) (huτ : τ ≤ 1/100) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hp : m.Profiles) :
    ∃ D C γ : ℝ, 1 ≤ D ∧ 0 < C ∧ 0 < γ ∧ ∀ᶠ A in atTop,
    ∀ {N θ M : ℝ} {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M)
      {t : ℝ} (e : s.Shot t), s.grid.firstFace t < s.grid.k → Alarm.Thermal.Slender t →
      ∀ (V : Input) (x : UnitTorus) {R U : ℝ}, D*Real.exp t ≤ R →
      R + 2*m.padding φ d.room.self_of_nhds.data.i s.grid (s.grid.firstFace t) ≤ U →
      ∀ᶠ p in Room.pinned W (testing U x),
        p.1 ∈ d.room.self_of_nhds.safe (s.grid.firstFace t) →
        p.2 ∈ d.room.self_of_nhds.safe (s.grid.firstFace t) →
        d.MildNearInputs e hτ V x R (C*Real.exp (-(γ*(R/Real.exp t)))) p.1 p.2 := by
  obtain ⟨D,C,γ,hD,hC,hγ,h⟩ := pinned_raw_inputs hτ huτ W φ m B hp
  refine ⟨D,C,γ,hD,hC,hγ,?_⟩
  filter_upwards [h] with A he N θ M s w d t e hj hs V x R U hR hu
  let g := d.room.self_of_nhds
  have hr := (mul_pos (zero_lt_one.trans_le hD) (Real.exp_pos t)).trans_le hR
  have hb : 0 ≤ m.padding φ g.data.i s.grid (s.grid.firstFace t) := by
    unfold Method.padding
    exact le_trans (mul_nonneg g.data.i.positive.le φ.radius_nonneg) (le_max_left _ _)
  have hc : R + m.padding φ g.data.i s.grid (s.grid.firstFace t) ≤ U :=
    le_trans (by linarith only [hb] : _ ≤ R + 2*m.padding φ g.data.i s.grid (s.grid.firstFace t)) hu
  have hd : R/5 + 2*m.padding φ g.data.i s.grid (s.grid.firstFace t) ≤ U :=
    le_trans (add_le_add (by linarith only [hr] : R/5 ≤ R) le_rfl) hu
  filter_upwards [he g hj e.arc hs (x:=x) hR hc, g.pinned_jet d.room V hj x hd]
    with p hf hg hz hz'
  exact ⟨hs,hr.le,by positivity,hf.1,hf.2,hg hz hz'⟩

variable {σ : ℝ}
def PinnedRaw (d : Board s w N θ M) (e : s.Shot y) (hσ : 0 < σ) (b₀ g : EarlierDrift)
    (D₀ J₁ K' C₁ C' D δ γ γ₀ : ℝ) :=
  ∀ (x : UnitTorus) {U : ℝ}, D₀*Real.exp y ≤ U →
    ∀ᶠ z in Room.pinned W (testing U x),
      d.room.self_of_nhds.EarlierFocusedWindow (obs) x z.1 z.2 U K' C₁ δ
        (C'*Real.exp (-(γ*(U/Real.exp y)))) ∧
      d.room.self_of_nhds.EarlierReturnGates (obs) x z.1 z.2 U J₁ g.L g.κ g.γ
        (Real.exp (-(g.α*(U/2/Real.exp y)))) ∧
      b₀.briefTest hσ d.room.self_of_nhds e.bound e.arc (U/2) x z.1 z.2 ∧
      (z.1 ∈ d.room.self_of_nhds.safe (obs) → z.2 ∈ d.room.self_of_nhds.safe (obs) →
        d.MildNearInputs e hσ 0 x (U/2) (D*Real.exp (-(γ₀*(U/2/Real.exp y)))) z.1 z.2)

theorem pinned_raw (hσ : 0 < σ) (uσ : σ ≤ 1/100)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (family : Alarm.Family m)
    (hβ : β ≤ 1/100000000) :
    ∃ (b₀ g : EarlierDrift) (D₀ J₁ K' C₁ C' D δ γ γ₀ : ℝ),
      1 ≤ D₀ ∧ 0 < J₁ ∧ 0 < D ∧ 0 < δ ∧ 0 < γ ∧ 0 < γ₀ ∧
      ∀ᶠ A in atTop, ∀ {N θ M C J y : ℝ} {x₀ : State} {s : Gauge W φ m B A}
        (d : Board s (-A,x₀,0) N θ M), Regime C N θ → Trajectory.Body.Safe β (2*J) A x₀ →
        ∀ {k : ℕ}, k < Tangent.Radii.count N A θ →
        Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
        ∀ e : s.Shot y, Alarm.Thermal.Slender y → d.PinnedRaw e hσ b₀ g D₀ J₁ K' C₁ C' D δ γ γ₀ := by
  obtain ⟨D₁,K',C₁,δ,C',γ,hD₁,_,_,hδ,_,hγ,hw⟩ := Room.pinned_columns W φ m B family
  obtain ⟨D₂,J₁,L,κ,η,α,hD₂,hJ,hL,hκ,hη,hα,hr⟩ := Room.pinned_gates W φ m B family
  let g : EarlierDrift := ⟨L,κ,η,α,hL,hκ,hη,hα⟩
  obtain ⟨D₃,b₀,hD₃,hx⟩ := Room.pinned_drift_inputs hσ uσ W φ m B family.profiles
  obtain ⟨D₄,D,γ₀,hD₄,hD,hγ₀,hy⟩ := pinned_near_inputs hσ uσ W φ m B family.profiles
  let D₀ := max (max D₁ D₂) (max (max (2*D₃) (2*D₄)) (8*(φ.radius+m.d.φ.radius)))
  have hb : D₁ ≤ D₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hc : D₂ ≤ D₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hd : 2*D₃ ≤ D₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have he : 2*D₄ ≤ D₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hpad : 8*(φ.radius+m.d.φ.radius) ≤ D₀ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨b₀,g,D₀,J₁,K',C₁,C',D,δ,γ,γ₀,hD₁.trans hb,hJ,hD,hδ,hγ,hγ₀,?_⟩
  filter_upwards [hw,hr,hx,hy] with A hw hr hx hy N θ M C J y x₀ s d h hs k hk hl hu e ht x U hU
  have hh := (d.earlier_shot_horizon e hβ hk hl hu).2.2
  have hp := (d.earlier_board_strength hs).1
  have ht₀ := (s.grid.onArc e.bound e.arc).before
  change s.grid.t (s.grid.firstFace y) ≤ RealAxis.HeatSymbol.time (-y) at ht₀
  rw [RealAxis.HeatSymbol.time,neg_neg] at ht₀
  have heq : Real.sqrt ((Real.exp y)^2) = Real.exp y := Real.sqrt_sq (Real.exp_pos _).le
  have h₀₁ := ((d.fit.site_le h (Nat.zero_le k) hk.le).trans hl).trans_eq heq.symm
  have h₁ := d.tiny_padding hp hh le_rfl h₀₁ ht₀
  rw [heq] at h₁
  have hR := Real.exp_pos y
  have h₂ : D₁*Real.exp y ≤ U := (mul_le_mul_of_nonneg_right hb hR.le).trans hU
  have h₃ : 3*(U/4) + m.padding φ d.room.self_of_nhds.data.i s.grid (s.grid.firstFace y) ≤ U := by
    linarith only [h₁,hU,mul_le_mul_of_nonneg_right hpad hR.le]
  have h₄ : D₂*Real.exp y ≤ U := (mul_le_mul_of_nonneg_right hc hR.le).trans hU
  have h₅ : D₃*Real.exp y ≤ U/2 := by linarith only [hU,mul_le_mul_of_nonneg_right hd hR.le]
  have h₆ : D₄*Real.exp y ≤ U/2 := by linarith only [hU,mul_le_mul_of_nonneg_right he hR.le]
  have hU₀ := (mul_nonneg (zero_le_one.trans hD₁) hR.le).trans h₂
  exact (hw d.room.self_of_nhds hh (x:=x) hR ((Real.sqrt_le_sqrt ht₀).trans_eq heq) h₂ h₃).and
    ((hr d.room.self_of_nhds hh e.arc (x:=x) h₄ h₃).and
      ((hx d.room.self_of_nhds hh e.arc ht (x:=x) (U:=U) h₅ (by linarith only [h₃,hU₀])).and
        (hy d e hh ht 0 x (U:=U) h₆ (by linarith only [h₃]))))



end Board
end Gauge
end Critical.Shield.Method.Vary
end