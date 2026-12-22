import Critical.SpatialRestartSlabEighth
import Critical.TransitFlatLast

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance boardJumpVectorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance boardJumpVectorSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance boardJumpVectorBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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


omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem end_panel_log (hl : l ≤ s.grid.k)
    (hj : i < l) {d : ℕ} (hD : (d:ℝ) ≤ D)
    (hd : radiusTime t ≤ A^d*s.grid.t (i+1))
    (hu : s.grid.t (i+1) ≤ radiusTime t) :
    s.grid.logPoint (i+1) ∈ Set.Icc (t - D*Real.log A) t := by
  have ha : 1 ≤ A := by linarith only [s.large]
  have hp := Real.log_nonneg ha
  have hx : Real.exp t^2 ≤ radiusTime t := le_rfl
  have hh : Real.exp (s.grid.logPoint (i+1))^2 = s.grid.t (i+1) := by
    have hu := s.grid.logPoint_time (i+1)
    rw [min_eq_left (show i+1 ≤ s.grid.k from (Nat.succ_le_of_lt hj).trans hl),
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





variable {E : Set (ℕ → Ω)}

theorem EarlierSize.end_insertions (hE : b.EarlierSize k X v a H c)
    (hd : CommonDecision h) (hd' : DecisionJets W φ m B)
    (hr : RateProbes s K) (hk : k = 0 ∨ (level) k ≤ i)
    (hl : l ≤ s.grid.k) (ht : t ∈ s.grid.arc l) (hi : i < l)
    (hu : radiusTime t ≤ A^o*s.grid.t (i+1)) (hL : 0 ≤ L)
    (he : MeasurableSet E) (he' : E ⊆ h.safe l) (p : Ends)
    (hp : h.Port hl ht γ) (he₀ : Real.exp A^7*Real.exp (-(γ*A^2)) ≤ 1)
    (hg : ∀ j ∈ Finset.Ico i l, ∀ y, Capped ((ν₀).restrict E) 128
      (fun z => h.frozenVectorRate j z v (b.earlierJet k X v a j z) y) L) :
    Capped ((ν₀).restrict E) 16
      (Shot.changeJet (h.contact hl ht) (b.earlierJet k X v a i) (b.earlierJet k X v a l) p)
      (gatePrice q A (radiusTime t) o * (q.setup.loss.K*A*(sensorBudget m (gateWidth A o)*L)) +
      gateError A γ * (4*(Real.exp (c*A)*H))) := by
  have ha : 1 ≤ A := by linarith only [s.large]
  have hS := (s.grid.onArc hl ht).before
  change s.grid.t l ≤ RealAxis.HeatSymbol.time (-t) at hS
  rw [RealAxis.HeatSymbol.time,neg_neg] at hS
  let Q := fun j z => h.frozenRate j z v (b.earlierJet k X v a j z)
  have he₁ (j) (hj : j ∈ Finset.Ico i l) := vector_payment ((Finset.mem_Ico.mp hj).2.trans_le hl)
    hd hr (he'.trans (Shot.later_safe h (Finset.mem_Ico.mp hj).2.le)) p.2
    (by unfold gateWidth; positivity : 0 ≤ gateWidth A o) hL (hg j hj)
  obtain ⟨Y,hY,hY',h'⟩ := panel_updates Q he₁ ha (Alarm.Mass.pos t) hS hl hu hL
  obtain ⟨U,hU,hU'⟩ := ((hE.2 l hl).sub (hE.2 i (hi.trans_le hl).le) (by decide)).mono_measure
    (Measure.restrict_le_self (s:=E))
  have hB := hY'.scale (gatePrice q A (radiusTime t) o)
  have hC := hU.scale (gateError A γ)
  rw [Real.norm_of_nonneg (gatePrice_nonneg _ s.pos.le (Alarm.Mass.pos t).le _)] at hB
  rw [Real.norm_of_nonneg (gateError_nonneg _ _),←add_mul,show (2:ℝ)+2=4 by norm_num] at hC
  suffices hh : Capped ((ν₀).restrict E) 128
      (Shot.changeJet (h.contact hl ht) (b.earlierJet k X v a i) (b.earlierJet k X v a l) p)
      (gatePrice q A (radiusTime t) o * (q.setup.loss.K*A*(sensorBudget m (gateWidth A o)*L)) +
      gateError A γ * (4*(Real.exp (c*A)*H))) by
    refine ((release_early hh he (by decide : 16 ≤ 128)).mono_measure
      Measure.restrict_le_self).major ?_
    filter_upwards [ae_restrict_mem he] with z hz
    rw [Set.indicator_of_mem hz]
  refine ⟨_,hB.add hC (by decide),?_⟩
  have hV := b.terminal_follows hd' (hd.jet v) X a hl hk
  filter_upwards [hU',ae_mono (Measure.restrict_mono he' le_rfl) hV] with z hz hz'
  refine (panel_tail hl ht hp he₀ _ _ z p (o:=o) (hY z) ?_).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hz (gateError_nonneg _ _)))
  intro u hu
  have heq : b.earlierJet k X v a l z-b.earlierJet k X v a i z =
      ∑ j ∈ Finset.Ico i l, s.update j (Q j z) := by
    rw [←Finset.sum_Ico_sub (fun j => b.earlierJet k X v a j z) hi.le]
    refine Finset.sum_congr rfl fun j hj => ?_
    dsimp only
    have ht' := hz' j hj
    dsimp only at ht'
    rw [ht',add_sub_cancel_left]
  rw [heq]
  exact h' z u hu


theorem AlignedReadings.end_vector (hP : b.AlignedReadings k X v a N H ε (t-1) D)
    (hE : b.EarlierSize k X v a H c)
    (hd : DecisionJets W φ m B)
    (hJ : ∀ i ≤ s.grid.k, ∀ z, h.jet v s.surface i z = h.frozenJet v s.surface i z)
    (hF : ∀ i (hi : i < s.grid.k), h.frozenFace hi = h.contact hi.le (s.grid.arc_right i))
    (hr : ReadySwitch s) (hβ : 1/β ≤ Real.exp A)
    (_hH : 0 ≤ H) (hk : k = 0 ∨ (level) k ≤ s.grid.firstFace (t-D*Real.log A))
    (hl : l ≤ s.grid.k) (ht : t ∈ s.grid.arc l) (hlo : l ≤ o)
    (hj : j < l) (hd₁ : radiusTime t ≤ A^(panelPower n)*s.grid.t (j+1))
    (hD : (thermalRange n:ℝ) ≤ D)
    (hs : b.Spaced (t-1) D n j)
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
  obtain ⟨pick,hi,hread,hρ,hq⟩ := hs.options (hj.trans_le hl) (hj.le.trans hlo) he zero_le_one hp
  have h₀ (u) : pick u+1 < s.grid.k :=
    (Nat.succ_le_of_lt (hi u)).trans_lt (hj.trans_le hl)
  have hy (u) : s.grid.logPoint (pick u+1) ∈ Set.Icc (t-D*Real.log A) t := by
    refine end_panel_log hl ((hi u).trans hj) hD ?_ ?_
    · rw [thermalRange,pow_add,mul_assoc]
      exact hd₁.trans (mul_le_mul_of_nonneg_left (hρ u).2 (by positivity))
    · have hh := (s.grid.onArc hl ht).before
      change s.grid.t l ≤ RealAxis.HeatSymbol.time (-t) at hh
      rw [RealAxis.HeatSymbol.time,neg_neg] at hh
      exact (s.grid.increasing (Nat.succ_le_of_lt ((hi u).trans hj)) hl).trans hh
  have hu (u) := hP.area (h₀ u) (hF (pick u) _) (hread u)
    (hμ.trans (Measure.restrict_mono (Shot.later_safe h ((hi u).trans hj).le) le_rfl))
    (hρ u).2 x
  have hf (u) : ∀ᵐ z ∂μ, h.FrozenFollows z v (fun j => b.earlierJet k X v a j z)
      (pick u) j := by
    have hu := hk.imp_right fun h' => h'.trans (s.grid.first_le (hy u).1)
    exact ae_mono (hμ.trans (Measure.restrict_mono (Shot.later_safe h hj.le) le_rfl))
      (b.terminal_follows hd hJ X a (hj.trans_le hl).le hu)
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
      (hz' r ((Finset.mem_Icc.mp hr).2.trans (hj.trans_le hl).le)))
  rw [sub_self,sensor_empty (hj.trans_le hl),one_mul,one_mul,one_mul,mul_zero,add_zero] at h₃
  have h₄ := (panel_sandwich ((hi u).trans (hj.trans_le hl)) (hF _ _) hr hβ z v.2.1 (V (pick u))).trans
    (mul_le_mul_of_nonneg_left hv (by positivity))
  have h₅ := h₃.trans (panel_fold han (pow_nonneg ha.le _) h₂ h₄ h₁ _)
  refine h₅.trans (mul_le_mul_of_nonneg_left ((add_le_add ?_ ?_).trans
    (le_abs_self _)) (pow_nonneg ha.le _))
  · exact (le_abs_self _).trans hr'
  · refine (le_abs_self _).trans ((hy' u).trans (Finset.single_le_sum (f:=fun r => Y r z) ?_ (Finset.mem_univ u)))
    exact fun r _ => (norm_nonneg _).trans (hy' r)



end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
