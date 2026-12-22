import PaperAlignment.PowerLensGateRaw
import PaperAlignment.PowerLensMildEvery
import PaperAlignment.EarlierFaceFloor

/-! At every intermediate microscopic switch the left and right tangents satisfy the stated bounds. The row can already include the most recent motion. The initial measure uses the actual floor. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulGateTrialulMildResultiEarlierFacePhysicalUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2300000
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
open Shot
variable {σ : ℝ} (hσ : 0 < σ)
variable {x : UnitTorus} (X : TangentV)
local notation "fz" => s.grid.logPoint (j+1)
local notation "ft" => s.grid.t (j+1)
local notation "fr" => Real.sqrt (ft)


open Alarm.OffBall Alarm.OffBall.Source Alarm.Selection
open scoped ProbabilityTheory
variable [HeatRatio]

/-- At fixed input accuracy the same calibrated candidates provide both the point and
    locality estimates and the actual difference across intermediate physical switches. -/
def GateCertified (d : Board s w N θ M) (k a v o : ℕ) :=
  ∀ y : ℝ, rad k ≤ Real.exp y → Real.exp y ≤ rad (k+1) →
    ∀ {S : Set (ℕ → Ω)}, d.GateEvent y S →
      MeasurableSet S ∧ (ν₀).real S ≤ ((A^(a+1+v+o))⁻¹)^128

def GateSuppression (d : Board s w N θ M) (y : ℝ) (V : (ℕ → Ω) → ℂ)
    (Q : ℝ) (v o : ℕ) :=
  ∀ {ι : Type} (I : Finset ι) (S : ι → Set (ℕ → Ω)), (I.card:ℝ) ≤ A^o →
    (∀ i ∈ I, d.GateEvent y (S i)) →
      Bound ν₀ 127 ((⋃ i ∈ I, S i).indicator V) ((A^v)⁻¹*Q)

theorem T_supp_gate_trial_switches (uσ : σ ≤ 1/100) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (K₀ : ℝ) (hK : 2 ≤ K₀) :
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ →
        ∃ (a : ℕ) (τ : ℝ), 0 < τ ∧ ∀ M : ℝ, ∀ v o : ℕ,
        ∀ᶠ N in atTop, ∀ {A C : ℝ} {x₀ : State} {s : Gauge W φ m B A}
          (d : Board s (-A,x₀,0) N θ M), Regime C N θ → Trajectory.Body.Safe β (2*J) A x₀ →
          Through (s.sample x₀) P (-β*A) (2*R) → d.FilteredAtEnd →
          ∀ {k : ℕ} (hk : k < Tangent.Radii.count N A θ) {a₁ b₁ : ℝ}, |a₁| ≤ A → |b₁| ≤ A → ∀ x : TangentV,
          let X := Tangent.Match.trial a₁ b₁ x₀.2.1 x
          let H := trialInput x₀.2.1 ⌊A⌋₊ x
          d.GateCertified k a v o ∧
          (∀ y : ℝ, Tangent.Radii.radius N A θ k ≤ Real.exp y →
            Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) → ∀ e : s.Shot y,
            d.MildPaper hσ e X k a H K₀ τ ∧ d.MildRare hσ e X k (a+1) H ∧
              d.MildSuppression hσ e X k v o H ∧ d.MildSuppressionRatio hσ e X k v o H) ∧
          ∀ {j : ℕ} (hj : j < s.grid.k),
            Tangent.Radii.radius N A θ k ≤ Real.exp (s.grid.logPoint (j+1)) →
            Real.exp (s.grid.logPoint (j+1)) < Tangent.Radii.radius N A θ (k+1) →
            ∀ {i : ℕ}, k ≤ i → i ≤ k+1 → ∀ (hi : i ≤ Tangent.Radii.count N A θ) (z : PT),
            d.MildFacePost hσ hi X hj k a H K₀ τ z ∧
              Bound ν₀ 64 (d.briefFaceEntry hσ hi X hj z) ((A^v)⁻¹*d.paperMajor X H k) := by
  have hT := FixedMass.talenti_sharp_sobolev_four
  have hK' : 0 < K₀+6+2 := by linarith only [hK]
  have hlow : ∀ᶠ β in 𝓝[>] (0:ℝ), β ≤ 1/(K₀+6+2) :=
    nhdsWithin_le_nhds (ge_mem_nhds (by positivity : 0 < 1/(K₀+6+2)))
  filter_upwards [Alarm.Selection.parameters
    (by norm_num : (0:ℝ) < 1/100) (by norm_num) (by norm_num : (0:ℝ) < 1/20000)
    (by norm_num),hlow] with β p hβ
  filter_upwards [p.sensorSetup φ W,p.restart_cover φ W hT,Gauge.exists_large (β:=β) W φ,
    mild_jump_every_window hσ uσ W φ (historyExponent (p.base φ)) (historyExponent_nonneg _) p.tiny,
    eventually_gt_atTop (0:ℝ)] with B hs hr hg hp hb
  obtain ⟨l⟩ := Alarm.Direct.exists_list
  obtain ⟨n,⟨hc,_⟩,hr⟩ := ((Trajectory.Chart.calibrated_heat φ W p hT le_rfl hb l).and (hr l)).exists
  let q := p.heatSeed φ W B
  let m := p.heatCandidate φ W B l n
  have hh : 103 < m.H := by unfold m; rw [hc.score]; norm_num
  have hδ : q.δ ≤ β := hc.gap.le
  obtain ⟨family⟩ := hc.family
  have hM := hg q m hc.step
  have hK₁ : 2 ≤ K₀+6 := by linarith only [hK]
  have he := hp m (p.candidate_history φ W B l n) (hs l n) hr hc.screens family hh hδ hM (K₀+6) hK₁
    (jump_history_fit m hK₁ hδ hβ)
  refine ⟨q,m,hM,?_⟩
  filter_upwards [gate_trigger_estimate W φ m family hh hb hδ p.tiny,
    he,jump_trigger_estimate W φ m family hh hb hδ p.tiny,
    jump_trigger_ratio_estimate W φ m family hh hb hδ p.tiny,
    jump_activation_end (W:=W) (φ:=φ) family hh hb hδ p.tiny hT,
    jump_safe family hh hb hδ p.tiny hT hr (jump_history_fit m hK₁ hδ hβ)]
    with R hgates he ht hu hact hsafe
  filter_upwards [hgates,he,ht,hu,hact,hsafe] with J hgates he ht hu hact hsafe
  intro θ hθ
  obtain ⟨a,τ,ht',he⟩ := he hθ
  refine ⟨a+6,τ,ht',?_⟩
  intro M v o
  obtain ⟨N₀,h₀'⟩ := eventually_atTop.1 (hact.and ((Gauge.account W φ m B).and
    ((brief_price_eventually hσ uσ q (historyExponent m+52)).and
      (((green_rate_zero (v+1)).eventually (ge_mem_nhds zero_lt_one)).and
        ((green_rate_zero (a+6+1+(v+1)+0+1)).eventually (ge_mem_nhds q.beta))))))
  filter_upwards [hgates (a+6+1+v+o),he M,ht (a+6+1+v+o),hu (a+6+1+v+o),hsafe,charged_moment W φ m B hh,
    eventually_ge_atTop N₀, eventually_ge_atTop (800:ℝ),eventually_ge_atTop q.setup.loss.K,
    eventually_ge_atTop (480*((↑(a+6:ℕ):ℝ)+1)/τ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100:ℝ))]
    with N hgates he ht hu hsafe hi hN₀ hN hn ha' hlog
  intro A C x₀ s d hreg hx hrun hfilter k hk a₁ b₁ ha hb₁ x X H
  obtain ⟨hw,hg,hq⟩ := d.earlier_board_strength hx
  have hn₁ : 1 ≤ (⌊A⌋₊:ℝ) := by linarith only [s.large,Nat.lt_floor_add_one A]
  have hX := d.trial_budget_floor hw hreg hg hq ha hb₁ hn₁ (Nat.floor_le s.pos.le) x
  have hH : 0 ≤ H := nonneg_of_mul_nonneg_right hX.nn (pow_pos s.pos 6)
  have he' (y : ℝ) (hl : Tangent.Radii.radius N A θ k ≤ Real.exp y)
      (hu' : Real.exp y ≤ Tangent.Radii.radius N A θ (k+1)) (e : s.Shot y) :=
    mild_trial_reduce hσ (e:=e) hk.le hH (he d hreg hx hrun hfilter hk y hl hu' e X hX)
  refine ⟨?_,?_,?_⟩
  · intro y hl hu' S hS
    exact hgates d hreg hx hrun hk y hl hu' hS
  · intro y hl hu' e
    obtain ⟨h₃,h₄⟩ := he' y hl hu' e
    refine ⟨h₃,h₄,?_,?_⟩
    · intro l hj hj' hl₀ z V ι I S hI he
      exact (h₄ hj hj' hl₀ z).2 v o I S hI (fun i hi => ht d hreg hx hrun hk y hl hu' e (he i hi))
    intro l hj hj' hl₀ z V ι I S hI he
    exact (h₄ hj hj' hl₀ z).2 v o I S hI (fun i hi => hu d hreg hx hrun hk y hl hu' e (he i hi))
  intro j hj hl hu' i hi₁ hi₂ hi₀ z
  refine ⟨d.mild_face_post_paper hσ X hk hi₁ hi₂ hi₀ hj hl hu' hH he' z,?_⟩
  have hw₀ : A/2 ≤ - -A := (half_le_self s.pos.le).trans_eq (neg_neg A).symm
  have hv : ‖x₀.2.1‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_pos hg]
    nlinarith only [hq,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg x₀.2.1)]
  obtain ⟨hact,hacc,hfee,hv',hg'⟩ := h₀' A (hN₀.trans d.fit.low)
  exact d.brief_switch_rows hσ uσ X hk hi₁ hi₂ hi₀ hj hl hu' hreg hN (hn.trans d.fit.low) p.tiny hK hH
    (d.floor_le_paperMajor hk.le X hH hlog) ht' (ha'.trans d.fit.low) hv' hg' hfee
    (hact d.room.self_of_nhds (neg_neg A) hx hrun) (hsafe d hx hrun)
    (hacc s) (hi d hw₀ hv X hX.global) he' z





end Board
end Gauge
end Critical.Shield.Method.Vary
end

