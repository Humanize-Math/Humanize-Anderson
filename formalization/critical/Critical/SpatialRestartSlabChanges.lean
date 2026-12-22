import Critical.SpatialRestartSlabChoices
import Critical.SpatialRestartMacroImport
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance restartMacroSlabChangesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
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
local instance macroSlabChangesSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance macroSlabChangesBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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

variable {μ : Measure (ℕ → Ω)} {κ Y : ℝ}
local notation "Z₀" => (ℕ → Ω)

local notation "η₁" => (1/100000000 : ℝ)
variable {D ε : ℝ} {n o l₀ : ℕ} {g δ : ℝ}
variable {b} [IsFiniteMeasure μ]

theorem AlignedReadings.area (hP : b.AlignedReadings k X v a N H ε t D)
    (hi : i+1 < s.grid.k) (he : h.frozenFace (Nat.lt_of_succ_lt hi) =
      h.contact (Nat.lt_of_succ_lt hi).le (s.grid.arc_right i))
    (hy : b.containsReading t D i)
    (hμ : μ ≤ (ν₀).restrict (h.safe i))
    (hR : s.grid.t (j+1) ≤ A^o*s.grid.t (i+1)) (x : UnitTorus) :
    Capped μ 128 (fun z => Board.area s j i
      (sandwich (h.frozenFace (Nat.lt_of_succ_lt hi)) z v.2.1 (b.earlierJet k X v a i z)) x)
      (A^(12+o*3)*(Real.exp (ε*N^((η₁)/2))*H)) := by
  have hh := hP i hi hy
  have hr : μ ≤ (ν₀).restrict (h.safe (s.grid.firstFace (s.grid.logPoint (i+1)))) := by
    rwa [first_full s hi]
  have h₀ := cast_rows (ht:=s.grid.pos _) (hh.mono hr) (panel_time hi)
  refine (panel_energy h₀ hR x).major ?_
  filter_upwards with z
  exact le_of_eq (congrArg (fun T => ‖Board.area s j i T x‖) (b.earlier_face hi he k X v a z))

theorem AlignedReadings.vector (hP : b.AlignedReadings k X v a N H ε t D)
    (hE : b.EarlierSize k X v a H c)
    (hd : DecisionJets W φ m B)
    (hJ : ∀ i ≤ s.grid.k, ∀ z, h.jet v s.surface i z = h.frozenJet v s.surface i z)
    (hF : ∀ i (hi : i < s.grid.k), h.frozenFace hi = h.contact hi.le (s.grid.arc_right i))
    (hr : ReadySwitch s) (hβ : 1/β ≤ Real.exp A)
    (_hH : 0 ≤ H) (hk : k = 0 ∨ (level) k ≤ s.grid.firstFace (t-D*Real.log A))
    (hl : l < s.grid.k) (ht : t ∈ s.grid.arc l) (hlo : l ≤ o)
    (hj : j < l) (hd₁ : s.grid.t (l+1) ≤ A^(panelPower n)*s.grid.t (j+1))
    (hD : (thermalRange n:ℝ) ≤ D)
    (hs : b.Spaced t D n j)
    (he : 0 ≤ δ) (hp : FrozenWindow s (thermalSpan n) n 1 K g C δ M κ l₀)
    (hcost : Real.exp (-g*A)*(99*Real.exp A^21)*
      (((s.grid.k:ℝ)+1)*(3*Real.exp (c*A)*H)) ≤ H)
    (hμ : μ ≤ (ν₀).restrict (h.safe l))
    (hnear : ∀ᵐ z ∂μ, Cloud.CompactPast s.grid (fun r => h.frozenMask r z) o n (thermalSpan n) A)
    (x : UnitTorus) :
    Capped μ 128 (fun z => h.frozenVectorRate j z v (b.earlierJet k X v a j z) x)
      (A^(thermalLift n)*(H+(((2*n:ℕ):ℝ)+1)*
        (A^(12+thermalSpan n*3)*(Real.exp (ε*N^((η₁)/2))*H)))) := by
  have ha := s.pos
  have han : 1 ≤ A := by linarith only [s.large]
  obtain ⟨pick,hi,hread,hρ,hq⟩ := hs.options (hj.trans hl) (hj.le.trans hlo) he zero_le_one hp
  have h₀ (u) : pick u+1 < s.grid.k :=
    (Nat.succ_le_of_lt (hi u)).trans_lt (hj.trans hl)
  have hy (u) : s.grid.logPoint (pick u+1) ∈ Set.Icc (t-D*Real.log A) t := by
    refine panel_log hl ht ((hi u).trans hj) hD ?_ ?_
    · rw [thermalRange,pow_add,mul_assoc]
      exact hd₁.trans (mul_le_mul_of_nonneg_left (hρ u).2 (by positivity))
    · have hh := (s.grid.onArc hl.le ht).before
      change s.grid.t l ≤ RealAxis.HeatSymbol.time (-t) at hh
      rw [RealAxis.HeatSymbol.time,neg_neg] at hh
      exact (s.grid.increasing (Nat.succ_le_of_lt ((hi u).trans hj)) hl.le).trans hh
  have hu (u) := hP.area (h₀ u) (hF (pick u) _) (hread u)
    (hμ.trans (Measure.restrict_mono (Shot.later_safe h ((hi u).trans hj).le) le_rfl))
    (hρ u).2 x
  have hf (u) : ∀ᵐ z ∂μ, h.FrozenFollows z v (fun j => b.earlierJet k X v a j z)
      (pick u) j := by
    have hu := hk.imp_right fun h' => h'.trans (s.grid.first_le (hy u).1)
    exact ae_mono (hμ.trans (Measure.restrict_mono (Shot.later_safe h hj.le) le_rfl))
      (b.terminal_follows hd hJ X a (hj.trans hl).le hu)
  obtain ⟨Z,hZ,hz⟩ := hE.total_all
  unfold Capped at hu
  choose Y hY hY' using hu
  have hs₀ := Bound.uniform_sum (T:=Y) (by decide : (128:ℕ) ≠ 0) Finset.univ (fun u _ => hY u)
  rw [Finset.card_univ,Fintype.card_fin,Nat.cast_succ] at hs₀
  let W₀ := Real.exp (-g*A)*(99*Real.exp A^21)
  have hW : Capped μ 128 (fun z => W₀*Z z) H := by
    refine ((hZ.capped.mono_measure (hμ.trans Measure.restrict_le_self)).weighted
      (show 0 ≤ W₀ by unfold W₀; positivity) ?_).mono hcost
    filter_upwards with z
    rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ W₀ by unfold W₀; positivity)]
  obtain ⟨R,hR,hrz⟩ := hW
  refine ((hR.add hs₀ (by decide)).capped.weighted (pow_nonneg ha.le _) ?_)
  filter_upwards [hnear,hrz,ae_mono (hμ.trans Measure.restrict_le_self) hz,
    ae_all_iff.mpr hY',ae_all_iff.mpr hf] with z hn hr' hz' hy' hf'
  obtain ⟨u,hu⟩ := hq z hn x
  let V := fun i => b.earlierJet k X v a i z
  have hv := hz' (pick u) ((Nat.le_succ _).trans (h₀ u).le)
  have h₁ := (le_add_of_nonneg_right (norm_nonneg _)).trans hv
  have h₂ : 0 ≤ Z z := (norm_nonneg _).trans h₁
  have h₃ := hu v (V j) V (c:=1) (Z:=Z z) zero_le_one (hf' u)
    (fun r hr => (le_add_of_nonneg_left (norm_nonneg _)).trans
      (hz' r ((Finset.mem_Icc.mp hr).2.trans (hj.trans hl).le)))
  rw [sub_self,sensor_empty (hj.trans hl),one_mul,one_mul,one_mul,mul_zero,add_zero] at h₃
  have h₄ := (panel_sandwich ((hi u).trans (hj.trans hl)) (hF _ _) hr hβ z v.2.1 (V (pick u))).trans
    (mul_le_mul_of_nonneg_left hv (by positivity))
  have h₅ := h₃.trans (panel_fold han (pow_nonneg ha.le _) h₂ h₄ h₁ _)
  refine h₅.trans (mul_le_mul_of_nonneg_left ((add_le_add ?_ ?_).trans
    (le_abs_self _)) (pow_nonneg ha.le _))
  · exact (le_abs_self _).trans hr'
  · refine (le_abs_self _).trans ((hy' u).trans (Finset.single_le_sum (f:=fun r => Y r z) ?_ (Finset.mem_univ u)))
    exact fun r _ => (norm_nonneg _).trans (hy' r)


theorem aligned_changes (q : Plan β) (m : Method q.setup) (n : ℕ) (ε : ℝ)
    {γ : ℝ} (hγ : 0 < γ) {g : ℝ} (hg : 0 < g) :
    ∀ᶠ A in atTop, ∀ {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
      [Nonempty Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier}
      {θ B D₀ : ℝ} {w : Input} {s : Gauge W φ m B A} {h : s.Room w} (b : FlatBoard h θ D₀)
      {k l o : ℕ} {X : Column} {v : Input} {a N H t D : ℝ},
      1 ≤ N → N ≤ A → 0 ≤ H → b.EarlierSize k X v a H (2*historyExponent m+60) →
      b.AlignedReadings k X v a N H ε t D →
      ReadySwitch s → ∀ (hl : l < s.grid.k) (ht : t ∈ s.grid.arc l), h.Port hl.le ht γ →
      l ≤ o → (thermalRange n:ℝ) ≤ D → (∀ j < l, s.grid.t (l+1) ≤ A^(panelPower n)*s.grid.t (j+1) → b.Spaced t D n j) →
      (k=0 ∨ (fun i => s.grid.firstFace (b.grid.atTime i)) k ≤ s.grid.firstFace (t-D*Real.log A)) →
      DecisionJets W φ m B → CommonDecision h →
      ∀ {K K' δ C M κ : ℝ} {l₀ : ℕ}, RateProbes s K' → 0 ≤ δ →
      FrozenWindow s (thermalSpan n) n 1 K (heatReserve m) C δ M κ l₀ →
      ∀ {E : Set (ℕ → Ω)}, MeasurableSet E → E ⊆ h.safe l →
      (∀ z ∈ E, Cloud.CompactPast s.grid (fun r => h.mask r z) o n (panelPower n) A) →
      ∀ (p : Ends) i, i < l → 4*s.grid.t (i+1) ≤ radiusTime t →
        s.grid.t (l+1) ≤ A^(panelPower n)*s.grid.t (i+1) →
        Capped ((Seed.product P : Measure (ℕ → Ω)).restrict E) 16 (changeJet (h.contact hl.le ht)
          (b.earlierJet k X v a i) (b.earlierJet k X v a l) p)
          ((Real.exp (2*g*A)*H)/radiusTime t^3) := by
  filter_upwards [terminal_lift hg n ε, panel_exp_cost q, panel_gate_costs m (panelPower n)
    hγ (2*historyExponent m+60) hg,
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (1/β))]
    with A ha hu hc hβ
  intro Ω _ _ _ P W φ θ B D₀ w s h b k l o X v a N H t D hn hn' hH hE hP hr hl ht
    hp hlo hD hs hk hd hc' K K' δ C M κ l₀ hpr he hF E hm hs' hnear p i hi htime hR
  have h₀ := h.observation_time hl.le ht
  change RealAxis.HeatSymbol.time (-t) ≤ 1 at h₀
  rw [RealAxis.HeatSymbol.time,neg_neg] at h₀
  have hμ : ((Seed.product P : Measure (ℕ → Ω)).restrict E) ≤
      ((Seed.product P : Measure (ℕ → Ω)).restrict (h.safe l)) := Measure.restrict_mono hs' le_rfl
  have hD' : (panelPower n:ℝ) ≤ D := (Nat.cast_le.mpr
    (Nat.le_add_right (panelPower n) (thermalSpan n))).trans hD
  have hi' := panel_log hl ht hi hD' hR (by linarith only [htime,s.grid.pos (i+1)])
  have hk' := hk.imp_right fun h' => h'.trans (s.grid.first_le hi'.1)
  have htpos := Alarm.Mass.pos t
  have hc₀ := hc.2 (Alarm.Mass.pos t) h₀ hH
  refine (hE.insertions hc' hd hpr hk' hl ht hi hR (L:=Real.exp (g*A)*H) (by positivity) hm hs' p hp hc.1 ?_).mono
    (hc₀.trans (div_le_self (div_nonneg (mul_nonneg (Real.exp_pos _).le hH)
      (pow_nonneg htpos.le _)) (by norm_num)))
  intro j hj y
  have h₁ := Finset.mem_Ico.mp hj
  have h₂ := hR.trans (mul_le_mul_of_nonneg_left (s.grid.increasing (Nat.succ_le_succ h₁.1)
    (Nat.succ_le_of_lt (h₁.2.trans hl))) (pow_nonneg s.pos.le _))
  have hs₀ := hs j h₁.2 h₂
  have h₃ := hu hH (Nat.cast_nonneg s.grid.k) s.grid.count (terminal_reserve m)
  exact (hP.vector hE hd (hc'.jet v) hc'.face hr hβ hH hk hl ht hlo h₁.2 h₂ hD hs₀ he
    hF h₃ hμ ((ae_restrict_mem hm).mono fun z hz => panel_depth hc' z (hnear z hz)) y).mono
    (ha hn hn' hH)


end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
