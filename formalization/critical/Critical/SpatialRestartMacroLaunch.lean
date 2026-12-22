import Critical.SpatialRestartMacroPanel
import Critical.TangentThermalPrebatch
import Critical.SpatialRestartMacroRows
import Critical.TransitEndMoment
import Critical.TangentThermalPreladder
import Critical.TangentDuoTrace
import Critical.TransitFrozenPropagate
import Critical.TangentThermalSlotEvents
import Critical.AnnulusFrozenArea
import Critical.TransitHeatFace

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance restartMacroLaunchFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}

local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}



variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal


local notation "last" => s.grid.firstFace (-β*A)


local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
variable {ρ : ℝ} {i j k l : ℕ}

open Even.Pieces Room Board
local instance macroLaunchSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance macroLaunchBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)


open Shot
local notation "sizeᵧ" => (A^3*Real.exp y)
local notation "r₁" => A^(θ/2)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "head₁" => s.grid.firstFace y
local notation "Dᵣ" => UnitTorusDomain
variable {X : Column}

variable {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ] {κ Y : ℝ}
local notation "Z₀" => (ℕ → Ω)

section
variable {n o : ℕ}

def passage (n : ℕ) (A B₀ Y H : ℝ) :=
  (((2*n:ℕ):ℝ)+1)*(B₀*A^10*(A^(panelPower n))^5*Y + H + Y)

/-- A finite family of old measurements can price the current strip. The
localized difference has a separate budget, including the derivative of
the insertions. The estimate holds on any measurable safe event. -/
theorem panel_limit {S : Set Z₀}
    (hS : MeasurableSet S)
    (hl : l < s.grid.k) (ht : t ∈ s.grid.arc l) (ho : l ≤ o)
    (hI : A^(panelPower n)*s.grid.t 0 ≤ s.grid.t (l+1))
    (hcloud : ∀ z ∈ S, Cloud.CompactPast s.grid (fun r => h.mask r z) o n (panelPower n) A)
    {Y₀ : ℝ} (p : Ends)
    (hest : ∀ i, ∀ hi : i < l,
      4*s.grid.t (i+1) ≤ radiusTime t →
      s.grid.t (l+1) ≤ A^(panelPower n)*s.grid.t (i+1) →
      let r := s.full_trial ((Nat.succ_le_of_lt hi).trans_lt hl)
      let E := S ∩ {z | priorShot (h:=h) r l t p z}
      Capped ((ν₀).restrict E) 128 (b.priorValue k X v a r hl.le ht p)
        (Y₀/radiusTime t^3))
    (hchange : ∀ i, i < l → 4*s.grid.t (i+1) ≤ radiusTime t →
      s.grid.t (l+1) ≤ A^(panelPower n)*s.grid.t (i+1) →
      Capped ((ν₀).restrict S) 16 (changeJet (h.contact hl.le ht)
        (b.earlierJet k X v a i) (b.earlierJet k X v a l) p) (Y/radiusTime t^3)) :
    Capped ((ν₀).restrict S) 16
      (h.terminalLive hl.le ht v ((b.terminalMotion k X).response l) a p)
      ((((2*n:ℕ):ℝ)+1)*((Y₀+Y)/radiusTime t^3)) := by
  obtain ⟨pick,hi,hb,hcov⟩ := prior_grid h hl ht ho hI
  let r := fun j => s.full_trial ((Nat.succ_le_of_lt (hi j)).trans_lt hl)
  let E := fun j => S ∩ {z | priorShot (h:=h) (r j) l t p z}
  have hm (j) : MeasurableSet (E j) := hS.inter (prior_meas _ _ _ _)
  let f := h.terminalLive hl.le ht v ((b.terminalMotion k X).response l) a p
  have hf (j) : Capped ((ν₀).restrict (E j)) 16 f ((Y₀+Y)/radiusTime t^3) := by
    have hu := hest _ (hi j) (hb j).1 (hb j).2
    have hv := (hchange _ (hi j) (hb j).1 (hb j).2).mono_measure
      (Measure.restrict_mono (show E j ⊆ S from inter_subset_left) le_rfl)
    rw [add_div]
    refine priced_difference (hm j) hu hv ?_
    intro z _
    have he := b.earlier_identity k X v a (r j) hl.le ht p z
    have h₀ : b.earlierJet k X v a (pick j) =
        b.earlierJet k X v a (s.grid.firstFace (s.grid.logPoint (pick j+1))) :=
      congrArg (b.earlierJet k X v a) (first_full s ((Nat.succ_le_of_lt (hi j)).trans_lt hl)).symm
    rw [h₀]
    exact he
  have hx := covered_slots (E:=Sᶜ) E hm hf (fun z hz _ => by
    have hv := not_not.mp hz
    obtain ⟨j,hj⟩ := hcov p z (hcloud z hv)
    exact ⟨j,hv,hj⟩)
  rw [compl_compl] at hx
  refine (hx.mono_measure Measure.restrict_le_self).major ?_
  filter_upwards [ae_restrict_mem hS] with z hz
  rw [Set.indicator_of_mem hz]

end

section
local notation "η₁" => (1/100000000 : ℝ)
variable {ε D : ℝ} {n o : ℕ}

private theorem active_measured (k : ℕ) (X : Column) (v : Input) (a : ℝ) (r : s.Shot y) :
    AEStronglyMeasurable (b.earlierMark k X v a r) ((ν₀).restrict (h.safe (head₁))) := by
  let o := h.contact r.bound r.arc
  have hb : StronglyMeasurable o.b.V := by
    have hh := s.potential_meas (s.grid.firstFace y) w
    rw [funext (h.potential (s.grid.firstFace y))] at hh
    exact hh
  have ht := h.jet_mem b.room (by decide : (128:ℕ) ≠ 0) r.bound v
  have hv := (memLp_congr_ae (h.tangentJet_eq b.room r.bound v)).mpr ht
  have hu := (b.terminalMotion k X).moment (by decide : (128:ℕ) ≠ 0) r.bound
  have hm := hv.sub (hu.const_smul (a:ℂ))
  exact (Shot.sandwich_mem o hb (fun z => h.bounded r.bound (restore W z)) hm v.2.1).1


variable {b}

theorem PastReadings.rows (hP : b.PastReadings k X v a N H ε t D)
    (hy : y ∈ Set.Icc (t - D*Real.log A) t) (r : s.Shot y) (hH : 0 ≤ H) :
    HeatRows ((ν₀).restrict (h.safe (head₁))) (b.earlierMark k X v a r)
      (h.contact r.bound r.arc).positive (Real.exp (ε*N^((η₁)/2))*H) :=
  ⟨b.active_measured k X v a r,by positivity,hP y hy r⟩

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem panel_log (hl : l < s.grid.k) (ht : t ∈ s.grid.arc l)
    (hj : i < l) {d : ℕ} (hD : (d:ℝ) ≤ D)
    (hd : s.grid.t (l+1) ≤ A^d*s.grid.t (i+1))
    (hu : s.grid.t (i+1) ≤ radiusTime t) :
    s.grid.logPoint (i+1) ∈ Set.Icc (t - D*Real.log A) t := by
  have ha : 1 ≤ A := by linarith only [s.large]
  have hp := Real.log_nonneg ha
  have hx : Real.exp t^2 ≤ s.grid.t (l+1) := by
    have hh : RealAxis.HeatSymbol.time (-t) ≤
        RealAxis.HeatSymbol.time (-(s.grid.logPoint (l+1))) := by
      rw [RealAxis.HeatSymbol.time,RealAxis.HeatSymbol.time,neg_neg,neg_neg]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr ht.2) 2
    rw [s.grid.logPoint_time,min_eq_left hl,RealAxis.HeatSymbol.time,neg_neg] at hh
    exact hh
  have hh : Real.exp (s.grid.logPoint (i+1))^2 = s.grid.t (i+1) := by
    have hu := s.grid.logPoint_time (i+1)
    rw [min_eq_left (show i+1 ≤ s.grid.k from (Nat.succ_le_of_lt hj).trans hl.le),
      RealAxis.HeatSymbol.time,neg_neg] at hu
    exact hu
  rw [←hh] at hu hd
  change _ ≤ Real.exp t^2 at hu
  have hg := hx.trans hd
  rw [show A^d = Real.exp (d*Real.log A) by rw [Real.exp_nat_mul, Real.exp_log s.pos],
    ←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add,Real.exp_le_exp] at hg
  rw [←Real.exp_nat_mul,←Real.exp_nat_mul,Real.exp_le_exp] at hu
  push_cast at hg hu
  constructor
  · linarith only [hg,mul_le_mul_of_nonneg_right hD hp,
      mul_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d) hp]
  linarith only [hu]

end

section
local notation "η₁" => (1/100000000 : ℝ)


theorem prior_cost {n : ℕ} {u V X Y C Q : ℝ}
    (hu : 0 < u) (hv : u ≤ 1) (hx : 0 < X) (hQ : Q ≤ 1) (h₁ : 0 ≤ H) (h₂ : 0 ≤ Y)
    (hc : 0 ≤ C) (ha : 0 < A) (hv' : u ≤ V) (hr : V ≤ A^(panelPower n)*X) :
    C*A^10*(u/X)^5*Y/u^3 + Q*H ≤ (C*A^10*(A^(panelPower n))^5*Y+H)/u^3 := by
  rw [add_div]
  refine add_le_add (div_le_div_of_nonneg_right ?_ (pow_nonneg hu.le _)) ?_
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hx).mpr (hv'.trans hr)) 5)
      (by positivity)) h₂
  exact (mul_le_of_le_one_left h₁ hQ).trans ((le_div_iff₀ (pow_pos hu 3)).mpr
    (mul_le_of_le_one_right h₁ (pow_le_one₀ hu.le hv)))

theorem terminal_report (q : Plan β) (c : ℝ) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ᶠ A in atTop,
    ∀ {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
      [Nonempty Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {m : Method q.setup}
      {θ B D₀ : ℝ} {w : Input} {s : Gauge W φ m B A} {h : s.Room w} (b : FlatBoard h θ D₀)
      {k l n o : ℕ} {X : Column} {v : Input} {a N H ε t D : ℝ},
      0 ≤ H → b.EarlierSize k X v a H c → b.PastReadings k X v a N H ε t D →
      ReadySwitch s → ∀ (hl : l < s.grid.k) (ht : t ∈ s.grid.arc l),
      Alarm.Thermal.Slender t → A^2*Real.exp t ≤ 1 →
      l ≤ o → (panelPower n:ℝ) ≤ D → A^(panelPower n)*s.grid.t 0 ≤ s.grid.t (l+1) →
      ∀ {S : Set (ℕ → Ω)}, MeasurableSet S → S ⊆ h.safe l →
      (∀ z ∈ S, Cloud.CompactPast s.grid (fun r => h.mask r z) o n (panelPower n) A) →
      ∀ {Y : ℝ} (p : Ends),
      (∀ i, i < l → 4*s.grid.t (i+1) ≤ radiusTime t →
        s.grid.t (l+1) ≤ A^(panelPower n)*s.grid.t (i+1) →
        Capped ((Seed.product P : Measure (ℕ → Ω)).restrict S) 16 (changeJet (h.contact hl.le ht)
          (b.earlierJet k X v a i) (b.earlierJet k X v a l) p) (Y/radiusTime t^3)) →
      Capped ((Seed.product P : Measure (ℕ → Ω)).restrict S) 16
        (h.terminalLive hl.le ht v ((b.terminalMotion k X).response l) a p)
        ((((2*n:ℕ):ℝ)+1)*((B₀*A^10*(A^(panelPower n))^5*(Real.exp (ε*N^((η₁)/2))*H)
          + H + Y)/radiusTime t^3)) := by
  obtain ⟨B₀,U,γ,h₀,_,hγ,he⟩ := prior_estimate q
  refine ⟨B₀,h₀,?_⟩
  filter_upwards [cross_small hγ c U,Real.tendsto_exp_atTop.eventually
    (eventually_ge_atTop (1/β)),eventually_ge_atTop (2:ℝ)] with A hc hb ha
  intro Ω _ _ _ P W φ m θ B D₀ w s h b k l n o X v a N H ε t D hH hV hP hr hl ht
    hs hR ho hD hI S hS hsafe hcloud Y p hchange
  refine b.panel_limit hS hl ht ho hI hcloud p ?_ hchange
  intro i hi hu hv r E
  have hh : i+1 < s.grid.k := (Nat.succ_le_of_lt hi).trans_lt hl
  have heq : s.grid.firstFace (s.grid.logPoint (i+1)) = i := first_full s hh
  have hil : s.grid.firstFace (s.grid.logPoint (i+1)) ≤ l := heq.trans_le hi.le
  have hprior : 4*(h.contact r.bound r.arc).S ≤ radiusTime t := by
    rw [panel_time hh]
    exact hu
  have ht' := panel_log hl ht hi hD hv (by linarith only [hu,s.grid.pos (i+1)])
  have hrow := (hP.rows ht' r hH).mono (Measure.restrict_mono
    ((show E ⊆ S from inter_subset_left).trans (hsafe.trans (Shot.later_safe h hil))) le_rfl)
  have hE := hS.inter (prior_meas (h:=h) r l t p)
  refine (he b r hV hr hb ha hil hl.le ht hs hR hprior p Measure.restrict_le_self hrow
    ((ae_restrict_mem hE).mono fun _ hz => hz.2)).mono ?_
  have htime : radiusTime t ≤ s.grid.t (l+1) := by
    have hh : RealAxis.HeatSymbol.time (-t) ≤
        RealAxis.HeatSymbol.time (-(s.grid.logPoint (l+1))) := by
      rw [RealAxis.HeatSymbol.time,RealAxis.HeatSymbol.time,neg_neg,neg_neg]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr ht.2) 2
    rw [s.grid.logPoint_time,min_eq_left hl,RealAxis.HeatSymbol.time,neg_neg] at hh
    exact hh
  have hu' : radiusTime t ≤ 1 := by
    have hp := h.observation_time hl.le ht
    change RealAxis.HeatSymbol.time (-t) ≤ 1 at hp
    rw [RealAxis.HeatSymbol.time,neg_neg] at hp
    exact hp
  have hi' : (h.contact r.bound r.arc).S⁻¹ ≤ Real.exp A^6 := by
    change (RealAxis.HeatSymbol.time (-(s.grid.logPoint (i+1))))⁻¹ ≤ _
    rw [RealAxis.HeatSymbol.time,neg_neg]
    exact (hr.2.2 h r.bound r.arc).start
  have hU := (h.contact r.bound r.arc).positive
  exact prior_cost (Alarm.Mass.pos t) hu' hU (hc hU hi') hH hrow.nonneg h₀ s.pos htime
    (by rw [panel_time hh]; exact hv)

end

section
theorem terminal_halt (X : Column) (hk : k = 0 ∨ (level) k ≤ i) :
    (b.terminalMotion k X).off (i+1) := by
  rcases hk with rfl|hk
  · intro j hj
    exact (Nat.not_lt_zero _ (FlatTape.pair_before b.grid b.ready h 0 j hj).1).elim
  exact b.terminalMotion_off X hk

/-- After the last auxiliary direction, the derivative and its noise
correction obey one linear update, even for the empty direction. -/
theorem terminal_follows (hd : DecisionJets W φ m B)
    (hj : ∀ i ≤ s.grid.k, ∀ z, h.jet v s.surface i z = h.frozenJet v s.surface i z)
    (X : Column) (a : ℝ) (hl : l ≤ s.grid.k) (hk : k = 0 ∨ (level) k ≤ i) :
    ∀ᵐ z ∂(ν₀).restrict (h.safe l),
      h.FrozenFollows z v (fun j => b.earlierJet k X v a j z) i l := by
  let d := b.terminalMotion k X
  let Y := fun z => (-a) • d.perturb.average (d.offset : Measure UnitTorus) z
  have he : ∀ᵐ z ∂(ν₀).restrict (h.safe l), ∀ j ≤ l,
      b.earlierJet k X v a j z = h.frozenJet v s.surface j z + h.frozenNoise (π₁) j z (Y z) := by
    refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun hj' => ?_
    have ht := ae_mono (Measure.restrict_mono (Shot.later_safe h hj') le_rfl)
      (h.tangentJet_eq b.room (hj'.trans hl) v)
    filter_upwards [ht] with z hz
    rw [earlierJet,correctedJet,hz,hj j (hj'.trans hl),(hd h (hj'.trans hl)).2.2]
    have h₁ : ∀ T : Op, (a:ℂ) • T = a • T := by
      intro T
      refine ContinuousLinearMap.ext fun f => ?_
      simp only [ContinuousLinearMap.smul_apply,Complex.coe_smul]
    rw [h₁,sub_eq_add_neg]
    unfold Y
    rw [map_smul,neg_smul]
    rfl
  have h₀ (j) (hj' : j ∈ Finset.Ico i l) :
      ∀ᵐ z ∂ν₀, (π₁) (j+1) (Y z) = 0 := by
    have hu := hk.imp_right fun h' => h'.trans (Finset.mem_Ico.mp hj').1
    filter_upwards [d.silent (by linarith only [s.large]) (b.terminal_halt X hu)] with z hz
    unfold Y
    rw [map_smul,hz,smul_zero]
  have h₁ : ∀ᵐ z ∂ν₀, ∀ j ∈ Finset.Ico i l, h.FrozenClean j z →
      h.frozenNoise (π₁) (j+1) z (Y z) = h.frozenNoise (π₁) j z (Y z) +
        s.update j (h.frozenRate j z 0 (h.frozenNoise (π₁) j z (Y z))) := by
    refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun hj' => ?_
    have ht := (Finset.mem_Ico.mp hj').2.trans_le hl
    filter_upwards [h.frozen_joint_step (π₁) ht,h₀ j hj'] with z hz hq
    exact hz (Y z) hq
  filter_upwards [he,ae_restrict_of_ae h₁,ae_restrict_mem (h.safe_meas hl)] with z hz hu hz'
  have hg := h.frozenSafe_good (k:=l) (z:=z) (by rwa [(hd h hl).2.1])
  have hf : h.FrozenFollows z 0 (fun j => h.frozenNoise (π₁) j z (Y z)) i l :=
    fun j hj' => hu j hj' (hg.2 j (Finset.mem_Ico.mp hj').2)
  intro j hj'
  have ht := (Finset.mem_Ico.mp hj').2
  dsimp only
  rw [hz (j+1) ht,hz j ht.le]
  exact h.frozen_augmented hl z v _ hf j hj'

end

section
local notation "η₁" => (1/100000000 : ℝ)


omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem panel_energy {T : Z₀ → Op} {o : ℕ}
    (hy : HeatRows μ T (s.grid.pos (i+1)) Y)
    (hR : s.grid.t (j+1) ≤ A^o*s.grid.t (i+1)) (x : UnitTorus) :
    Capped μ 128 (fun z => Board.area s j i (T z) x) (A^(12+o*3)*Y) := by
  let V := hy.measured.mk T
  have he : V =ᵐ[μ] T := hy.measured.ae_eq_mk.symm
  have hc := pow_nonneg (s.grid.pos (i+1)).le 3
  have ht (p : Ends) : Bound μ 128 (frozenEntry s i 1 V p) Y := by
    refine ((hy.prices p).major ?_).bound
      (frozenEntry_meas hy.measured.stronglyMeasurable_mk p).aestronglyMeasurable
    filter_upwards [he] with z hz
    unfold frozenEntry
    rw [hz,one_mul,Real.norm_of_nonneg (mul_nonneg hc (norm_nonneg _)),
      Reading.report,norm_mul,Complex.norm_real,Real.norm_of_nonneg hc]
  have h₀ := frozen_area_moment zero_lt_one hy.measured.stronglyMeasurable_mk hR x ht
  simp only [one_mul] at h₀
  refine h₀.capped.major ?_
  filter_upwards [he] with z hz
  change ‖Board.area s j i (T z) x‖ ≤ ‖Board.area s j i (V z) x‖
  rw [hz]

theorem earlier_face (hi : i+1 < s.grid.k)
    (he : h.frozenFace (Nat.lt_of_succ_lt hi) = h.contact (Nat.lt_of_succ_lt hi).le
      (s.grid.arc_right i))
    (k : ℕ) (X : Column) (v : Input) (a : ℝ) (z : Z₀) :
    sandwich (h.frozenFace (Nat.lt_of_succ_lt hi)) z v.2.1 (b.earlierJet k X v a i z) =
      b.earlierMark k X v a (s.full_trial hi) z := by
  rw [he,earlierMark]
  have hu {l m : ℕ} (e : l = m) (hl : l ≤ s.grid.k) (hm : m ≤ s.grid.k)
      (ht : s.grid.logPoint (i+1) ∈ s.grid.arc l) (ht' : s.grid.logPoint (i+1) ∈ s.grid.arc m) :
      h.contact hl ht = h.contact hm ht' := by subst m; rfl
  rw [hu (first_full s hi) (s.full_trial hi).bound (Nat.lt_of_succ_lt hi).le
    (s.full_trial hi).arc (s.grid.arc_right i),first_full s hi]

end

section
local notation "η₁" => (1/100000000 : ℝ)

variable {ε D : ℝ} {n o : ℕ}

omit [StandardBorelSpace Ω] [Nonempty Ω] [IsFiniteMeasure μ] in
theorem cast_rows {s' t' : ℝ} {hs : 0 < s'} {ht : 0 < t'}
    {T : Z₀ → Op} (hy : HeatRows μ T hs Y) (he : s' = t') : HeatRows μ T ht Y := by
  subst t'
  exact hy

variable {b}

theorem PastReadings.area (hP : b.PastReadings k X v a N H ε t D)
    (hi : i+1 < s.grid.k) (he : h.frozenFace (Nat.lt_of_succ_lt hi) =
      h.contact (Nat.lt_of_succ_lt hi).le (s.grid.arc_right i))
    (hH : 0 ≤ H) (hy : s.grid.logPoint (i+1) ∈ Set.Icc (t - D*Real.log A) t)
    (hμ : μ ≤ (ν₀).restrict (h.safe i))
    (hR : s.grid.t (j+1) ≤ A^o*s.grid.t (i+1)) (x : UnitTorus) :
    Capped μ 128 (fun z => Board.area s j i
      (sandwich (h.frozenFace (Nat.lt_of_succ_lt hi)) z v.2.1 (b.earlierJet k X v a i z)) x)
      (A^(12+o*3)*(Real.exp (ε*N^((η₁)/2))*H)) := by
  let r := s.full_trial hi
  have hh := hP.rows hy r hH
  have hr : μ ≤ (ν₀).restrict (h.safe (s.grid.firstFace (s.grid.logPoint (i+1)))) := by
    rwa [first_full s hi]
  have h₀ := cast_rows (ht:=s.grid.pos _) (hh.mono hr) (panel_time hi)
  refine (panel_energy h₀ hR x).major ?_
  filter_upwards with z
  exact le_of_eq (congrArg (fun T => ‖Board.area s j i T x‖) (b.earlier_face hi he k X v a z))

end


end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
