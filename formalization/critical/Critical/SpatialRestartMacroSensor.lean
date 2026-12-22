import Critical.TransitFrozenOptions
import Critical.AnnulusPointBudget
import Critical.SpatialRestartMacroLaunch
import Critical.TransitFrozenSensor
import Critical.AnnulusFrozenVectorJoint
import Critical.TangentThermalGateBudget
import Critical.TangentThermalPrepool

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance restartMacroSensorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance macroSensorSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance macroSensorBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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
local notation "η₁" => (1/100000000 : ℝ)

variable {b}

theorem EarlierSize.total_all (hV : b.EarlierSize k X v a H c) :
    ∃ Z : Z₀ → ℝ, Bound ν₀ 128 Z (((s.grid.k:ℝ)+1)*(3*Real.exp (c*A)*H)) ∧
      ∀ᵐ z ∂ν₀, ∀ i ≤ s.grid.k, ‖kinetic v.2.1‖+‖b.earlierJet k X v a i z‖ ≤ Z z := by
  choose Y hY hy using fun i : Fin (s.grid.k+1) => hV.total (Nat.le_of_lt_succ i.isLt)
  refine ⟨fun z => ∑ i, Y i z, ?_, ?_⟩
  · simpa only [Finset.card_univ,Fintype.card_fin,Nat.cast_succ] using
      (Bound.uniform_sum (T:=Y) (by decide : (128:ℕ) ≠ 0) Finset.univ (fun i _ => hY i))
  filter_upwards [ae_all_iff.mpr hy] with z hz
  have hn (i) (_ : i ∈ (Finset.univ : Finset (Fin (s.grid.k+1)))) : 0 ≤ Y i z :=
    (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hz i)
  intro i hi
  exact (hz ⟨i,Nat.lt_succ_of_le hi⟩).trans (Finset.single_le_sum hn (Finset.mem_univ _))


omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem panel_sandwich (hi : i < s.grid.k) (he : h.frozenFace hi =
    h.contact hi.le (s.grid.arc_right i)) (hr : ReadySwitch s) (hβ : 1/β ≤ Real.exp A)
    (z : Z₀) (v : State) (T : Op) :
    ‖sandwich (h.frozenFace hi) z v T‖ ≤ 96*Real.exp A^21 * (‖kinetic v‖ + ‖T‖) := by
  let o := h.contact hi.le (s.grid.arc_right i)
  have hp := hr.2.2 h hi.le (s.grid.arc_right i)
  have ht : o.S⁻¹ ≤ Real.exp A^6 := by
    change (RealAxis.HeatSymbol.time (-(s.grid.logPoint (i+1))))⁻¹ ≤ _
    rw [RealAxis.HeatSymbol.time,neg_neg]
    exact hp.start
  have hu : ‖o.G z‖ ≤ Real.exp A :=
    (o.solve z).choose_spec.2.trans ((div_le_div_of_nonneg_right
      (h.observation_time hi.le (s.grid.arc_right i)) q.beta.le).trans hβ)
  have hv := Shot.marked_price o z v T (Real.one_le_exp_iff.mpr s.pos.le) hu (hp.bare z) ht
  have hh := Reading.base_lower o (h.observation_time hi.le (s.grid.arc_right i))
  have hs := o.positive
  have hb : 0 < o.base := by linarith only [hs,hh]
  have hx : o.base⁻¹ ≤ 2*Real.exp A^6 := by
    calc
      _ ≤ (o.S/2)⁻¹ := (inv_le_inv₀ hb (show 0 < o.S/2 by positivity)).mpr (by linarith only [hh])
      _ = 2*o.S⁻¹ := by rw [inv_div,div_eq_mul_inv]
      _ ≤ _ := by gcongr
  rw [he,Shot.sandwich]
  refine (norm_smul_le ((-(o.base^2)⁻¹:ℝ):ℂ) (o.G z * markedLeg o z v T)).trans ?_
  rw [Complex.norm_real,Real.norm_eq_abs,abs_neg,
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),←inv_pow]
  exact (mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr hb.le) hx 2)
    ((norm_mul_le _ _).trans (mul_le_mul hu hv (norm_nonneg _) (Real.exp_pos _).le))
    (norm_nonneg _) (sq_nonneg _)).trans_eq (by ring)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem panel_exp_cost (q : Plan β) :
    ∀ᶠ A in atTop, ∀ {g c H : ℝ}, 0 ≤ H → ∀ {r : ℝ}, 0 ≤ r →
    r ≤ q.setup.loss.K*A → c+40 ≤ g →
    (Real.exp (-g*A)*(99*Real.exp A^21))*((r+1)*(3*Real.exp (c*A)*H)) ≤ H := by
  have hh : ∀ᶠ A : ℝ in atTop, 297*(q.setup.loss.K*A+1) ≤ Real.exp (19*A) := by
    filter_upwards [eventually_ge_atTop (297*(|q.setup.loss.K|+1)),eventually_ge_atTop (1:ℝ)]
      with A ha hu
    have h₀ : 0 ≤ A := by linarith only [hu]
    have h₁ := Real.add_one_le_exp (19*A/2)
    have h₂ : A ≤ Real.exp (19*A/2) := by linarith only [h₁,h₀]
    have h₃ := mul_le_mul (ha.trans h₂) h₂ h₀ (Real.exp_pos _).le
    rw [←Real.exp_add,show 19*A/2+19*A/2 = 19*A by ring] at h₃
    linarith only [hu,h₃,mul_le_mul_of_nonneg_right (le_abs_self q.setup.loss.K) h₀]
  filter_upwards [hh,eventually_ge_atTop (0:ℝ)] with A ha h₀
  intro g c H hH r hr hu hg
  calc
    _ = 297*(r+1)*Real.exp ((-g+21+c)*A)*H := by
      rw [show (-g+21+c)*A = -g*A+21*A+c*A by ring,Real.exp_add,Real.exp_add,
        show Real.exp (21*A) = Real.exp A^21 by rw [←Real.exp_nat_mul];norm_num]
      ring
    _ ≤ Real.exp (19*A)*Real.exp (-(19*A))*H := by
      apply mul_le_mul_of_nonneg_right _ hH
      apply mul_le_mul (le_trans _ ha) _ (Real.exp_pos _).le (Real.exp_pos _).le
      · linarith only [hu]
      · exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hg h₀])
    _ = H := by rw [←Real.exp_add, add_neg_cancel,Real.exp_zero,one_mul]

end

section
local notation "η₁" => (1/100000000 : ℝ)

def thermalSpan (n : ℕ) := 1+2+2*(4*n)
def thermalLift (n : ℕ) := (thermalSpan n+2)*(6*n+7)
def thermalRange (n : ℕ) := panelPower n + thermalSpan n

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem sensor_empty (hj : j < s.grid.k) (z : Z₀) (x : UnitTorus) :
    ‖h.frozenVectorRate j z 0 0 x‖ = 0 := by
  apply norm_eq_zero.mpr
  funext u
  have hh := h.frozen_slope_add hj z 0 0 0
    (testing (m.C*(⌊A⌋₊:ℝ)*Real.sqrt (s.grid.t (j+1))) x)
    ((m.probes (Real.sqrt (s.grid.t (j+1)))).p u x)
  rw [zero_add] at hh
  exact (add_eq_left.mp hh.symm)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem panel_fold {Y Z δ : ℝ}
    (hA : 1 ≤ A) (hV : 0 ≤ Y) (hz : 0 ≤ Z) {T V : ℝ}
    (hT : T ≤ 96*Real.exp A^21 * Z)
    (hv : V ≤ Z) (X : ℝ) :
    Y*Real.exp (-δ*A)*V + Y*(X+Real.exp (-δ*A)*(T+2*Z)) ≤
      Y*(Real.exp (-δ*A)*(99*Real.exp A^21)*Z + X) := by
  have he : 1 ≤ Real.exp A^21 := one_le_pow₀ (Real.one_le_exp_iff.mpr (zero_le_one.trans hA))
  have hx : V + (T+2*Z) ≤ 99*Real.exp A^21*Z := by
    linarith only [hv,hT,mul_le_mul_of_nonneg_right he hz]
  rw [show Y*Real.exp (-δ*A)*V + Y*(X+Real.exp (-δ*A)*(T+2*Z)) =
    Y*(Real.exp (-δ*A)*(V+(T+2*Z))+X) by ring, mul_assoc (Real.exp (-δ*A)) (99*_)]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le) le_rfl) hV

variable {b}
variable {n o l₀ : ℕ} {D ε g δ : ℝ}

theorem PastReadings.vector (hP : b.PastReadings k X v a N H ε t D)
    (hE : b.EarlierSize k X v a H c)
    (hd : DecisionJets W φ m B)
    (hJ : ∀ i ≤ s.grid.k, ∀ z, h.jet v s.surface i z = h.frozenJet v s.surface i z)
    (hF : ∀ i (hi : i < s.grid.k), h.frozenFace hi = h.contact hi.le (s.grid.arc_right i))
    (hr : ReadySwitch s) (hβ : 1/β ≤ Real.exp A)
    (hH : 0 ≤ H) (hk : k = 0 ∨ (level) k ≤ s.grid.firstFace (t-D*Real.log A))
    (hl : l < s.grid.k) (ht : t ∈ s.grid.arc l) (hlo : l ≤ o)
    (hj : j < l) (hd₁ : s.grid.t (l+1) ≤ A^(panelPower n)*s.grid.t (j+1))
    (hD : (thermalRange n:ℝ) ≤ D)
    (hs : A^(thermalSpan n)*s.grid.t 0 ≤ s.grid.t (j+1))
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
  obtain ⟨pick,hi,hρ,hq⟩ := h.frozen_options (f:=1) (hj.trans hl) (hj.le.trans hlo)
    le_rfl hs he zero_le_one hp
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
  have hu (u) := hP.area (h₀ u) (hF (pick u) _) hH (hy u)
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

end

section
local notation "η₁" => (1/100000000 : ℝ)

open Alarm.OffBall.Collar Outer.Residual

variable {E : Set (ℕ → Ω)} {o : ℕ}

theorem sensor_measured (j : ℕ) (hj : j ≤ s.grid.k)
    (k : ℕ) (X : Column) (v : Input) (a : ℝ) :
    AEStronglyMeasurable (b.earlierJet k X v a j) ((ν₀).restrict (h.safe j)) := by
  have ht := h.jet_mem b.room (by decide : (128:ℕ) ≠ 0) hj v
  have hv := (memLp_congr_ae (h.tangentJet_eq b.room hj v)).mpr ht
  have hu := (b.terminalMotion k X).moment (by decide : (128:ℕ) ≠ 0) hj
  exact (hv.sub (hu.const_smul (a:ℂ))).1

variable {b}

structure CommonDecision (h : s.Room w) : Prop where
  jet : ∀ v i, i ≤ s.grid.k → ∀ z, h.jet v s.surface i z = h.frozenJet v s.surface i z
  face : ∀ i (hi : i < s.grid.k), h.frozenFace hi = h.contact hi.le (s.grid.arc_right i)
  mask : ∀ i, i < s.grid.k → ∀ z, h.mask i z = h.frozenMask i z
  vector : ∀ i, i < s.grid.k → ∀ z v D y,
    h.vectorRate i z v D y = h.frozenVectorRate i z v D y
  rate : ∀ i, i < s.grid.k → ∀ z v D, h.maskRate i z v D = h.frozenRate i z v D

theorem vector_payment (hj : j < s.grid.k) (hd : CommonDecision h)
    (hp : RateProbes s K) (hE : E ⊆ h.safe j)
    (x : UnitTorus) (hR : 0 ≤ R) {L : ℝ} (hL : 0 ≤ L)
    (hg : ∀ y, Capped ((ν₀).restrict E) 128
      (fun z => h.frozenVectorRate j z v (b.earlierJet k X v a j z) y) L) :
    ∃ Y : Z₀ → ℝ, (∀ z, 0 ≤ Y z) ∧ Bound ((ν₀).restrict E) 128 Y (sensorBudget m R * L) ∧
      ∀ z u, dist u x ≤ R*Real.sqrt (s.grid.t (j+1)) →
        |h.frozenRate j z v (b.earlierJet k X v a j z) u| ≤ Y z := by
  have ht := b.sensor_measured j hj.le k X v a
  let V := ht.mk _
  have hev : ∀ᵐ z ∂(ν₀).restrict E, b.earlierJet k X v a j z = V z :=
    ae_mono (Measure.restrict_mono hE le_rfl) ht.ae_eq_mk
  let F := fun z y => ‖h.frozenVectorRate j z v (V z) y‖
  have hF : Measurable (Function.uncurry F) :=
    (h.frozen_vector_joint hj v ht.stronglyMeasurable_mk).norm
  have hf (z) : ∃ d : ℝ, ∀ y, F z y ≤ d := by
    refine ⟨sensorCost q K*s.grid.t (j+1)*(‖kinetic v.2.1‖*s.reserve+‖V z‖), fun y => ?_⟩
    exact h.frozen_kinetic_sensor hj z hp (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (mul_nonneg (norm_nonneg _) s.reserve_pos.le)) y
  have hpf (y) : eLpNorm (fun z => F z y) (128:ℕ) ((ν₀).restrict E) ≤ ENNReal.ofReal L := by
    obtain ⟨Y,hY,hy⟩ := hg y
    refine le_trans (eLpNorm_mono_ae ?_) hY.upper
    filter_upwards [hev,hy] with z hz hz'
    unfold F
    rw [norm_norm,←hz]
    exact hz'.trans (le_abs_self _)
  obtain ⟨Y,hY,hy,hy',hq⟩ := h.mask_local_moment hj v (b.earlierJet k X v a j)
    (show 0 < (128:ℕ) by decide) hL hR F hF (fun z y => norm_nonneg _) hf hpf x
    (by filter_upwards [hev] with z hz u _ _ y _;rw [hd.vector j hj,hz])
  refine ⟨Y,hY,⟨mul_nonneg (sensorBudget_nonneg _ _) hL,hy,hy'⟩,?_⟩
  intro z y hy
  rw [←hd.rate j hj]
  exact hq z y hy

end

section
local notation "η₁" => (1/100000000 : ℝ)

variable {E : Set (ℕ → Ω)} {o : ℕ} {S : ℝ} {x : UnitTorus}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem panel_tail (hl : l ≤ s.grid.k) (ht : t ∈ s.grid.arc l)
    (hp : h.Port hl ht γ) (he : Real.exp A^7*Real.exp (-(γ*A^2)) ≤ 1)
    (U V : Z₀ → Op) (z : Z₀) (p : Ends) (hh : 0 ≤ H)
    (hV : ∀ f : UnitTorusDomain, Screen.Supported f (testing (Room.saved (s:=s) l) p.2) →
      ‖(V z-U z) (f:H₀)‖ ≤ q.setup.M*A^o / radiusTime t*H*‖(f:H₀)‖) :
    let a := h.contact hl ht
    ‖Shot.changeJet a U V p z‖ ≤ gatePrice q A (radiusTime t) o * H +
      gateError A γ * ‖V z-U z‖ := by
  intro a
  let S := radiusTime t
  let κ := heatPeak/β
  let f := fun x => a.G z (Shot.markedSource a x)
  have hS : a.S = S := by
    change RealAxis.HeatSymbol.time (-t) = _
    rw [RealAxis.HeatSymbol.time,neg_neg]
    rfl
  have hs : 0 < S := Alarm.Mass.pos t
  have h1 : S ≤ 1 := hS.symm.le.trans (h.observation_time hl ht)
  have hh' (x : UnitTorus) : ‖f x‖ ≤ κ/S := by
    rw [← hS]
    exact released_source a (h.observation_time hl ht) z x
  have hk : 0 ≤ κ/S := (norm_nonneg _).trans (hh' p.1)
  obtain ⟨u,hu,hu'⟩ := hp.tail z p.2
  have hn : ‖(u:H₀)‖ ≤ (κ+1)/S := by
    rw [add_div]
    have hb : ‖(u:H₀)‖ ≤ ‖(u:H₀)-f p.2‖ + ‖f p.2‖ := by
      simpa only [sub_add_cancel] using norm_add_le ((u:H₀)-f p.2) (f p.2)
    refine hb.trans ?_
    rw [norm_sub_rev,add_comm]
    exact add_le_add (hh' _) ((hu'.trans he).trans (one_le_div hs |>.mpr h1))
  have hd := (hV u hu).trans (mul_le_mul_of_nonneg_left hn
    (mul_nonneg (div_nonneg (mul_nonneg q.setup.nonneg (pow_nonneg s.pos.le _)) hs.le) hh))
  have hr := ((V z-U z).le_opNorm _).trans (mul_le_mul_of_nonneg_left hu' (norm_nonneg _))
  change ‖⟪f p.1,(V z-U z) (f p.2)⟫_ℂ‖ ≤ _
  rw [← sub_add_cancel (f p.2) (u:H₀),map_add,inner_add_right]
  refine (norm_add_le _ _).trans ?_
  rw [add_comm]
  exact add_le_add ((norm_inner_le_norm _ _).trans
    ((mul_le_mul (hh' _) hd (norm_nonneg _) hk).trans_eq (by
      change κ/S*(q.setup.M*A^o/S*H*((κ+1)/S)) = κ*(κ+1)*q.setup.M*A^o/S^3*H
      ring))) ((norm_inner_le_norm _ _).trans
    ((mul_le_mul (hp.bounded z p.1) hr (norm_nonneg _) (by positivity)).trans_eq (by
      unfold gateError;ring)))



omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem panel_updates (Q : ℕ → Z₀ → C(UnitTorus,ℝ))
    (hq : ∀ j ∈ Finset.Ico i l, ∃ Y : Z₀ → ℝ, (∀ z, 0 ≤ Y z) ∧
      Bound ((ν₀).restrict E) 128 Y (sensorBudget m (gateWidth A o) * L) ∧
      ∀ z u, dist u x ≤ gateWidth A o*Real.sqrt (s.grid.t (j+1)) → |Q j z u| ≤ Y z)
    (ha : 1 ≤ A) (hs : 0 < S) (ht : s.grid.t l ≤ S)
    (hl : l ≤ s.grid.k) (hu : S ≤ A^o*s.grid.t (i+1)) (hL : 0 ≤ L) :
    ∃ Y : Z₀ → ℝ, (∀ z, 0 ≤ Y z) ∧
      Bound ((ν₀).restrict E) 128 Y ((q.setup.loss.K*A)*(sensorBudget m (gateWidth A o)*L)) ∧
      ∀ z, ∀ f : UnitTorusDomain, Screen.Supported f (testing (Room.saved (s:=s) l) x) →
        ‖(∑ k ∈ Finset.Ico i l, s.update k (Q k z)) (f:H₀)‖ ≤
          q.setup.M*A^o/S*Y z*‖(f:H₀)‖ := by
  let T := Finset.Ico i l
  have hQ (k) (hk : k ∈ T) := gate_range (s:=s) (k:=k) ha hs ht
    (hu.trans (mul_le_mul_of_nonneg_left
      (s.grid.increasing (Nat.succ_le_succ (Finset.mem_Ico.mp hk).1) ((Finset.mem_Ico.mp hk).2.trans_le hl))
      (pow_nonneg (by positivity) o)))
  have he (k) (hk : k ∈ T) := hq k hk
  choose! Y hY hb hy using he
  refine ⟨fun z => ∑ k ∈ T, Y k z,fun z => Finset.sum_nonneg fun k hk => hY k hk z,?_,?_⟩
  · have hh : T.card ≤ s.grid.k := by unfold T; rw [Nat.card_Ico]; omega
    exact (Bound.uniform_sum (T:=Y) (by decide : (128:ℕ) ≠ 0) T hb).mono
      (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hh).trans s.grid.count)
        (mul_nonneg (sensorBudget_nonneg _ _) hL))
  intro z f hf
  dsimp only
  rw [ContinuousLinearMap.sum_apply,Finset.mul_sum,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => (applied_update k _ (hY k hk z) f hf
    (fun u hu => hy k hk z u (hu.trans (hQ k hk).1))).trans ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hQ k hk).2
    (hY k hk z)) (norm_nonneg _)

end

section
local notation "η₁" => (1/100000000 : ℝ)

variable {b} {E : Set (ℕ → Ω)} {o : ℕ}

theorem EarlierSize.insertions (hE : b.EarlierSize k X v a H c)
    (hd : CommonDecision h) (hd' : DecisionJets W φ m B)
    (hr : RateProbes s K) (hk : k = 0 ∨ (level) k ≤ i)
    (hl : l < s.grid.k) (ht : t ∈ s.grid.arc l) (hi : i < l)
    (hu : s.grid.t (l+1) ≤ A^o*s.grid.t (i+1)) (hL : 0 ≤ L)
    (he : MeasurableSet E) (he' : E ⊆ h.safe l) (p : Ends)
    (hp : h.Port hl.le ht γ) (he₀ : Real.exp A^7*Real.exp (-(γ*A^2)) ≤ 1)
    (hg : ∀ j ∈ Finset.Ico i l, ∀ y, Capped ((ν₀).restrict E) 128
      (fun z => h.frozenVectorRate j z v (b.earlierJet k X v a j z) y) L) :
    Capped ((ν₀).restrict E) 16
      (Shot.changeJet (h.contact hl.le ht) (b.earlierJet k X v a i) (b.earlierJet k X v a l) p)
      (gatePrice q A (radiusTime t) o * (q.setup.loss.K*A*(sensorBudget m (gateWidth A o)*L)) +
      gateError A γ * (4*(Real.exp (c*A)*H))) := by
  have ha : 1 ≤ A := by linarith only [s.large]
  have hS := (s.grid.onArc hl.le ht).before
  change s.grid.t l ≤ RealAxis.HeatSymbol.time (-t) at hS
  rw [RealAxis.HeatSymbol.time,neg_neg] at hS
  have htime : radiusTime t ≤ s.grid.t (l+1) := by
    have hh : RealAxis.HeatSymbol.time (-t) ≤
        RealAxis.HeatSymbol.time (-(s.grid.logPoint (l+1))) := by
      rw [RealAxis.HeatSymbol.time,RealAxis.HeatSymbol.time,neg_neg,neg_neg]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr ht.2) 2
    rw [s.grid.logPoint_time,min_eq_left hl,RealAxis.HeatSymbol.time,neg_neg] at hh
    exact hh
  let Q := fun j z => h.frozenRate j z v (b.earlierJet k X v a j z)
  have he₁ (j) (hj : j ∈ Finset.Ico i l) := vector_payment ((Finset.mem_Ico.mp hj).2.trans hl)
    hd hr (he'.trans (Shot.later_safe h (Finset.mem_Ico.mp hj).2.le)) p.2
    (by unfold gateWidth; positivity : 0 ≤ gateWidth A o) hL (hg j hj)
  obtain ⟨Y,hY,hY',h'⟩ := panel_updates Q he₁ ha (Alarm.Mass.pos t) hS hl.le (htime.trans hu) hL
  obtain ⟨U,hU,hU'⟩ := ((hE.2 l hl.le).sub (hE.2 i (hi.trans hl).le) (by decide)).mono_measure
    (Measure.restrict_le_self (s:=E))
  have hB := hY'.scale (gatePrice q A (radiusTime t) o)
  have hC := hU.scale (gateError A γ)
  rw [Real.norm_of_nonneg (gatePrice_nonneg _ s.pos.le (Alarm.Mass.pos t).le _)] at hB
  rw [Real.norm_of_nonneg (gateError_nonneg _ _),←add_mul,show (2:ℝ)+2=4 by norm_num] at hC
  suffices hh : Capped ((ν₀).restrict E) 128
      (Shot.changeJet (h.contact hl.le ht) (b.earlierJet k X v a i) (b.earlierJet k X v a l) p)
      (gatePrice q A (radiusTime t) o * (q.setup.loss.K*A*(sensorBudget m (gateWidth A o)*L)) +
      gateError A γ * (4*(Real.exp (c*A)*H))) by
    refine ((release_early hh he (by decide : 16 ≤ 128)).mono_measure
      Measure.restrict_le_self).major ?_
    filter_upwards [ae_restrict_mem he] with z hz
    rw [Set.indicator_of_mem hz]
  refine ⟨_,hB.add hC (by decide),?_⟩
  have hV := b.terminal_follows hd' (hd.jet v) X a hl.le hk
  filter_upwards [hU',ae_mono (Measure.restrict_mono he' le_rfl) hV] with z hz hz'
  refine (panel_tail hl.le ht hp he₀ _ _ z p (o:=o) (hY z) ?_).trans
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

end

section
local notation "η₁" => (1/100000000 : ℝ)

theorem panel_gate_local (m : Method q.setup) (o : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ A in atTop, ∀ {S H : ℝ}, 0 < S → 0 ≤ H →
      gatePrice q A S o * (q.setup.loss.K*A*
        (sensorBudget m (gateWidth A o)*(Real.exp (b*A)*H))) ≤ Real.exp (2*b*A)*H/S^3/4 := by
  let c : ℝ := ((heatPeak/β)*(heatPeak/β+1)*q.setup.M)*q.setup.loss.K*sensorBudget m 2
  let k := (o+1)+((o+2)*4)
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) b hb).const_mul c
  rw [mul_zero] at he
  filter_upwards [eventually_ge_atTop (1:ℝ),
    he.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4))]
    with A ha he S H hS hH
  rw [Real.rpow_natCast,neg_mul,Real.exp_neg,← mul_assoc,←div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)] at he
  have hk := q.setup.loss.pos
  have hp := gatePrice_nonneg q (by positivity : 0 ≤ A) hS.le o
  calc
    _ ≤ gatePrice q A S o * (q.setup.loss.K*A*
        ((sensorBudget m 2*A^((o+2)*4))*(Real.exp (b*A)*H))) := by
      gcongr; exact gate_poly m o ha
    _ = c*A^k*Real.exp (b*A)*H/S^3 := by
      unfold k
      rw [pow_add _ (o+1) ((o+2)*4),pow_succ _ o]
      unfold c gatePrice
      ring
    _ ≤ (1/4*Real.exp (b*A))*Real.exp (b*A)*H/S^3 := by gcongr
    _ = _ := by
      rw [mul_assoc (1/4:ℝ),← Real.exp_add,show b*A+b*A = 2*b*A by ring]
      ring

theorem panel_gate_costs (m : Method q.setup) (o : ℕ) {γ : ℝ} (hγ : 0 < γ) (c : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ A in atTop, Real.exp A^7*Real.exp (-(γ*A^2)) ≤ 1 ∧
      ∀ {S H : ℝ}, 0 < S → S ≤ 1 → 0 ≤ H →
        gatePrice q A S o * (q.setup.loss.K*A*
          (sensorBudget m (gateWidth A o)*(Real.exp (b*A)*H))) +
        gateError A γ * (4*(Real.exp (c*A)*H)) ≤ Real.exp (2*b*A)*H/S^3/2 := by
  filter_upwards [panel_gate_local m o hb,eventually_ge_atTop ((14+c)/γ),
    eventually_ge_atTop (7/γ),eventually_ge_atTop (8/b),eventually_ge_atTop (1:ℝ)]
    with A hl hk he ha h₀
  have hn₀ : 0 ≤ A := by linarith
  constructor
  · rw [←Real.exp_nat_mul,←Real.exp_add, Real.exp_le_one_iff]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hγ).mp he) hn₀]
  intro S H hs hs' hh
  have h₁ : gateError A γ * Real.exp (c*A) ≤ 1 := by
    rw [gateError,←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add,Real.exp_le_one_iff]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hγ).mp hk) hn₀]
  have h₂ : gateError A γ * (4*(Real.exp (c*A)*H)) ≤ Real.exp (2*b*A)*H/S^3/4 := by
    have hu : 16 ≤ Real.exp (2*b*A) := by linarith only [Real.add_one_le_exp (2*b*A),(div_le_iff₀ hb).mp ha]
    have hv := (mul_le_mul_of_nonneg_right hu hh).trans (le_div_self
      (by positivity : 0 ≤ Real.exp (2*b*A)*H) (by positivity) (pow_le_one₀ hs.le hs' (n:=3)))
    linarith only [hv,mul_le_mul_of_nonneg_right h₁ hh]
  linarith only [hl hs hh,h₂]



theorem terminal_exp_poly (c : ℝ) (d : ℕ) {g : ℝ} (hg : 0 < g) :
    ∀ᶠ A : ℝ in atTop, c*A^d ≤ Real.exp (g*A) := by
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (d:ℝ) g hg).const_mul c
  rw [mul_zero] at he
  filter_upwards [he.eventually (ge_mem_nhds zero_lt_one)] with A ha
  rwa [Real.rpow_natCast,neg_mul,Real.exp_neg,←mul_assoc,←div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _),one_mul] at ha

theorem terminal_sublinear {g : ℝ} (hg : 0 < g) (ε : ℝ) :
    ∀ᶠ A in atTop, ∀ {N : ℝ}, 1 ≤ N → N ≤ A → ε*N^((η₁)/2) ≤ g*A := by
  filter_upwards [eventually_ge_atTop ((|ε|/g)^2)] with A ha N hn hu
  have h₀ : 0 ≤ A := zero_le_one.trans (hn.trans hu)
  have he := (Real.le_sqrt (by positivity) h₀).mpr ha
  have ht := (div_le_iff₀ hg).mp he
  calc
    _ ≤ |ε| * N^((η₁)/2) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ (Real.sqrt A*g)*Real.sqrt A := by
      refine mul_le_mul ht ?_ (by positivity) (by positivity)
      rw [Real.sqrt_eq_rpow]
      exact (Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (η₁)/2 ≤ 1/2)).trans
        (Real.rpow_le_rpow (by positivity) hu (by norm_num))
    _ = _ := by rw [mul_comm _ g,mul_assoc,←sq,Real.sq_sqrt h₀]

theorem terminal_amplify {g : ℝ} (hg : 0 < g) (ε : ℝ) (V : ℝ)
    (d : ℕ) :
    ∀ᶠ A in atTop, ∀ {N H : ℝ}, 1 ≤ N → N ≤ A → 0 ≤ H →
      V*A^d*(Real.exp (ε*N^((η₁)/2))*H) ≤ Real.exp (g*A)*H := by
  filter_upwards [terminal_exp_poly V d (half_pos hg),terminal_sublinear (half_pos hg) ε]
    with A ha hy N H hn hu hh
  rw [←mul_assoc]
  refine mul_le_mul_of_nonneg_right ((mul_le_mul ha (Real.exp_le_exp.mpr (hy hn hu))
    (Real.exp_pos _).le (Real.exp_pos _).le).trans_eq ?_) hh
  rw [←Real.exp_add,show g/2*A+g/2*A=g*A by ring]

end


end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
