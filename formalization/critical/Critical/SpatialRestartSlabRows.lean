import Critical.TangentDuoDepthRows
import Critical.SpatialRestartSlabField
import Critical.AnnulusEvenCore
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance restartMacroSlabRowsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance macroSlabRowsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance macroSlabRowsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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

open Tangent.Match

theorem slab_error (a : PulseLensCharges q) (c D : ℝ) :
    ∀ᶠ A in atTop, ∀ {H S t : ℝ}, 0 ≤ H → 0 < S → S ≤ t →
      t ≤ 1 → S⁻¹ ≤ Real.exp A^6 →
      liveError A c H D a.γ a.T a.ε S t ≤ 2*H := by
  filter_upwards [eventually_ge_atTop (1:ℝ),cross_small a.hγ c D,
    cross_small a.hε c a.T] with A hp h₁ h₂ H S t hh hs hu ht hv
  have he : a.T/t ≤ a.T*A/S^2 :=
    div_le_div₀ (by have := a.hT; positivity) (le_mul_of_one_le_right a.hT.le hp)
      (sq_pos_of_pos hs) ((show S^2 ≤ S by rw [sq]; exact mul_le_of_le_one_right hs.le (hu.trans ht)).trans hu)
  have hc : (a.T/t)^2*Real.exp (-(a.ε*A^2))*(4*Real.exp (c*A)*H) ≤
      crossFee A c a.T a.ε S * H := by
    have ha' := one_le_pow₀ (Real.one_le_exp_iff.mpr (zero_le_one.trans hp)) (n:=9)
    have hq : (a.T/t)^2*4 ≤ 72*Real.exp A^9*(a.T*A/S^2)^2*3 := by
      have hl' : 4 ≤ 72*Real.exp A^9*3 := by linarith only [ha']
      rw [mul_right_comm _ _ (3:ℝ),mul_comm]
      have := a.hT
      have := hs.trans_le hu
      exact mul_le_mul hl' (pow_le_pow_left₀ (by positivity) he 2) (sq_nonneg _) (by positivity)
    unfold crossFee
    exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right hq
      (show 0 ≤ Real.exp (-(a.ε*A^2))*Real.exp (c*A)*H by positivity)).trans_eq (by ring))
  have hm := mul_le_of_le_one_left hh (h₁ hs hv)
  have hn := mul_le_of_le_one_left hh (h₂ hs hv)
  rw [liveError,two_mul]
  exact add_le_add hm (hc.trans hn)

theorem slab_growth (C : ℝ) :
    ∀ᶠ N in atTop, ∀ {A H θ : ℝ}, N ≤ A → A ≤ 2*N → 0 ≤ H → θ ≤ 1/5000000000 →
      ∀ {y t : ℝ}, y ≤ t → t-y ≤ θ*Real.log A+1 →
      let S := (Real.exp t)^2/(Real.exp y)^2
      S ≤ A ∧
        2*H + C*S^5*(N^(1/50:ℝ)*H) + N^(1/25:ℝ)*H ≤
        Real.sqrt (Cubic.Warm.reach N)*(N^(1/10:ℝ)*H) := by
  filter_upwards [eventually_ge_atTop (2:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 10000),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/100)).eventually (eventually_ge_atTop C),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/50)).eventually (eventually_ge_atTop 4),
    Cubic.Warm.reach_large.eventually (eventually_ge_atTop 1)]
    with N hn hl hc hm hr A H θ ha ha' hh hθ y t _ ht S
  have hN : 1 ≤ N := by linarith only [hn]
  have hn₀ := zero_lt_one.trans_le hN
  have hA := hN.trans ha
  have hp := Real.log_nonneg hA
  have hlog : Real.log A ≤ 2*Real.log N := by
    refine le_trans (Real.log_le_log (zero_lt_one.trans_le hA)
      (ha'.trans (show 2*N ≤ N^2 by rw [sq];gcongr))) ?_
    rw [Real.log_pow]
    norm_num
  have hθ' := mul_le_mul_of_nonneg_right hθ hp
  have hs : S = Real.exp (2*(t-y)) := by
    unfold S
    rw [mul_sub, Real.exp_sub, two_mul t,two_mul y,Real.exp_add,Real.exp_add,sq,sq]
  have hg : S^5 ≤ N^(1/100:ℝ) := by
    rw [hs,←Real.exp_nat_mul,Real.rpow_def_of_pos hn₀,Real.exp_le_exp]
    norm_num
    linarith only [ht,hθ',hlog,hl]
  refine ⟨?_,?_⟩
  · rw [hs,← Real.le_log_iff_exp_le (zero_lt_one.trans_le hA)]
    have h₀ := Real.log_le_log hn₀ ha
    linarith only [ht,hθ',hlog,hl,h₀]
  have hc' : C*S^5*(N^(1/50:ℝ)*H) ≤ N^(1/25:ℝ)*H := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul hc hg (by unfold S;positivity)
      (by positivity)) (by positivity : 0 ≤ N^(1/50:ℝ)*H)).trans_eq ?_
    rw [← Real.rpow_add hn₀,←mul_assoc,← Real.rpow_add hn₀]
    norm_num
  have hm' : 4*(N^(1/25:ℝ)*H) ≤ N^(1/10:ℝ)*H := by
    refine (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ N^(1/25:ℝ)*H)).trans_eq ?_
    rw [←mul_assoc,← Real.rpow_add hn₀]
    norm_num
  have hv := le_mul_of_one_le_left hh (Real.one_le_rpow hN (by norm_num : (0:ℝ) ≤ 1/25))
  have hr' : 1 ≤ Real.sqrt (Cubic.Warm.reach N) := (Real.one_le_sqrt).mpr hr
  refine le_trans ?_ (le_mul_of_one_le_left (show 0 ≤ N^(1/10:ℝ)*H by positivity) hr')
  linarith only [hm',hc',hv]

theorem slab_split {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℂ} {E : Set Ω} (hE : MeasurableSet E)
    {D Y : ℝ} (h₁ : Capped (μ.restrict E) 128 f D)
    (h₂ : Capped (μ.restrict Eᶜ) 128 f Y) : Capped μ 128 f (D+Y) := by
  obtain ⟨U,hU,hu⟩ := h₁
  obtain ⟨V,hV,hv⟩ := h₂
  refine ⟨_,(hU.indicator hE).add (hV.indicator hE.compl) (by decide),?_⟩
  filter_upwards [(ae_restrict_iff' hE).mp hu,(ae_restrict_iff' hE.compl).mp hv] with z hz hz'
  by_cases hh : z ∈ E
  · simpa [Set.indicator,hh] using hz hh
  simpa [Set.indicator,hh] using hz' hh

/-- No mask touched one of the two observation balls during a single
interval of the coarse grid. -/
def slabCalm (h : s.Room w) (i l : ℕ) (p : Ends) (t : ℝ) :=
  {z | Rest h i l p.1 (A^2*Real.exp t) z} ∩ {z | Rest h i l p.2 (A^2*Real.exp t) z}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem measurable_slabCalm (h : s.Room w) (i l : ℕ) (p : Ends) (t : ℝ) :
    MeasurableSet (slabCalm h i l p t) := (rest_event _ _ _ _ _).inter (rest_event _ _ _ _ _)

section
variable {x : State} {h₀ : s.Room (-A,x,0)} (b : FlatBoard h₀ θ D₀)

/-- Charge only observations near an intervening activation. -/
def RareRows (X : Column) (N H d : ℝ) : Prop :=
  ∀ j < b.grid.part.count, -A/100-(d+1)*Real.log A ≤ b.grid.atTime j →
    ∀ {t : ℝ}, t ∈ Ioc (b.grid.atTime j) (b.grid.atTime (j+1)) → t < -β*A →
    ∀ (r : s.Shot t) (p : Ends),
    let U := slabCalm h₀ (s.grid.firstFace (b.grid.atTime j)) (s.grid.firstFace t) p t
    let V := b.earlierMark j X (forward (Tangent.Radii.radius A A θ 0) x.2.1 X) (Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X) r
    Capped (((ν₀).restrict (h₀.safe (s.grid.firstFace t))).restrict Uᶜ) 128
      (fun z => Reading.report (h₀.contact r.bound r.arc).positive (V z) p) (N^(1/25:ℝ)*H)
end

theorem short_rows (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (hd : DecisionJets W φ m B) (c : ℝ) :
    ∀ᶠ N in atTop, ∀ {A H θ D₀ : ℝ} {x : State}
      {s : Gauge W φ m B A} {h : s.Room (-A,x,0)} (b : FlatBoard h θ D₀)
      {X : Column} {d : ℝ},
      N ≤ A → A ≤ 2*N → 0 ≤ H → θ ≤ 1/5000000000 →
      (∀ j < s.grid.k, ∀ z, h.mask j z = h.frozenMask j z) →
      (∀ j < b.grid.part.count, b.EarlierSize j X (forward (Tangent.Radii.radius A A θ 0) x.2.1 X)
        (Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X) H c) →
      (∀ j ≤ b.grid.part.count, b.observedDepth j X (s.flat_shot b.grid j) ≤ N^(1/50:ℝ)*H) →
      b.RareRows X N H d → b.ShortRows X N (N^(1/10:ℝ)*H) d := by
  obtain ⟨C,κ,hC,hκ,hf⟩ := Slab.exposed_price q.beta
    (by unfold heatCost; positivity : 0 ≤ heatCost)
  obtain ⟨a₀⟩ := pulse_lens_charges q
  let L := 2*Reading.pulseCost + C
  let U := (2+C)^2*(1+radialCost hκ)
  obtain ⟨A₀,h₀⟩ := eventually_atTop.1
    ((switch_ready W φ m B).and (slab_error a₀ c (a₀.D+L)))
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (1/β),eventually_ge_atTop (2*Real.pi/β),
    Cubic.Warm.reach_large.eventually (eventually_ge_atTop 1),slab_growth U]
    with N hn₀ hn hβ hπ hr hg
  intro A H θ D₀ x s h b X d hN hA hH hθ hs he h₁ h₂ j hj hj' t ht ht' r
  have hn' := zero_lt_one.trans_le hn
  have hp := q.beta
  have hu := s.pos
  have hv := (h₁ j hj.le)
  rcases ht.1.eq_or_lt with h'|h'
  · subst t
    refine hv.trans ?_
    have hc : N^(1/50:ℝ) ≤ N^(1/10:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
    exact (mul_le_mul_of_nonneg_right hc hH).trans
      (le_mul_of_one_le_left (by positivity) (Real.one_le_sqrt.mpr hr))
  let y := b.grid.atTime j
  let r' := s.flat_shot b.grid j
  let Q := h.contact r.bound r.arc
  let O := h.contact r'.bound r'.arc
  let u := forward (Tangent.Radii.radius A A θ 0) x.2.1 X
  let a := Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X
  have hs₀ : Q.S = Real.exp t^2 := by change RealAxis.HeatSymbol.time (-t) = _;rw [RealAxis.HeatSymbol.time,neg_neg]
  have ho : O.S = Real.exp y^2 := by change RealAxis.HeatSymbol.time (-y) = _;rw [RealAxis.HeatSymbol.time,neg_neg]
  have hlt : O.S < Q.S := by
    rw [ho,hs₀]
    exact pow_lt_pow_left₀ (Real.exp_lt_exp.mpr h') (Real.exp_pos _).le (by decide)
  have hil : s.grid.firstFace y ≤ s.grid.firstFace t := s.grid.first_le (h'.le.trans r.arc.2)
  have hβ' : 1/β ≤ Real.exp A := (hβ.trans hN).trans (by linarith only [Real.add_one_le_exp A])
  have ht₀ : Alarm.Thermal.Slender t := by
    have hπ' := (div_le_iff₀ hp).mp (hπ.trans hN)
    refine ⟨Real.exp_le_one_iff.mpr (by nlinarith only [ht',hu,hp]),?_⟩
    rw [←le_div_iff₀ (Real.exp_pos t),one_div,←Real.exp_neg]
    linarith only [hπ',ht',Real.add_one_le_exp (-t)]
  have hs' : Alarm.Thermal.Slender (-Q.s) := by change Alarm.Thermal.Slender (-(-t));rwa [neg_neg]
  have hp₀ (z : Z₀) : Decay.Prepared (Q.b.V z) (Real.exp (-Q.s)) heatCost := by
    change Decay.Prepared (Q.b.V z) (Real.exp (-(-t))) heatCost
    rw [neg_neg]
    exact h.prior_prepared r.bound r.arc (Real.exp_pos _) hs₀ z
  have hleg := fun z => hf Q O h.cube rfl rfl hs' hlt.le z (hp₀ z)
  have hgap : t-y ≤ θ*Real.log A+1 := by
    refine (sub_le_sub ht.2 (le_refl y)).trans ?_
    unfold y
    rw [FlatGrid.atTime, FlatGrid.atTime,min_eq_left (show j+1 ≤ b.grid.part.count from hj),
      min_eq_left hj.le]
    exact (b.grid.part.widths j hj).2
  obtain ⟨hsw,hch⟩ := h₀ A (hn₀.trans hN)
  have hh : O.S⁻¹ ≤ Real.exp A^6 := by
    rw [ho]
    exact (hsw s).2.2 h r'.bound r'.arc |>.start
  have hcost := hch hH O.positive hlt.le (h.observation_time r.bound r.arc) hh
  have hmax := (hg hN hA hH hθ h'.le hgap).2
  change 2*H + U*(Real.exp t^2/Real.exp y^2)^5*(N^(1/50:ℝ)*H) + N^(1/25:ℝ)*H ≤ _ at hmax
  rw [←hs₀,←ho] at hmax
  let F := b.earlierMark j X u a r'
  have hrow : ∀ p : Ends, Capped ((ν₀).restrict (h.safe (s.grid.firstFace y))) 128
      (fun z => Reading.report O.positive (F z) p) (N^(1/50:ℝ)*H) :=
    (b.observedDepth_iff j X r' (v:=u) rfl (by positivity)).mp hv
  apply (b.observedDepth_iff j X r (v:=u) rfl (by positivity)).mpr
  intro p
  let E := slabCalm h (s.grid.firstFace y) (s.grid.firstFace t) p t
  let μ := ((ν₀).restrict (h.safe (s.grid.firstFace t))).restrict E
  have hE : MeasurableSet E := measurable_slabCalm _ _ _ _ _
  have hm : μ ≤ (ν₀).restrict (h.safe (s.grid.firstFace y)) :=
    Measure.restrict_le_self.trans (Measure.restrict_mono (Shot.later_safe h hil) le_rfl)
  have hm' : μ ≤ ν₀ := hm.trans Measure.restrict_le_self
  have he' := (he j hj).warm_approx hd hs r' r (hsw s) hβ' hil p a₀ hκ hC ht₀ hlt.le
    hleg hm' (by
      filter_upwards [ae_restrict_mem hE,
        ae_mono Measure.restrict_le_self (ae_restrict_mem (h.safe_meas r.bound))] with z hz hz'
      refine ⟨hz',?_⟩
      intro x hx
      simp only [mem_insert_iff,mem_singleton_iff] at hx
      rcases hx with rfl|rfl
      · exact hz.1
      · exact hz.2)
  have ha := Slab.passive_moment hlt hs'.1 hκ hleg
    (b.earlier_measured j X u a r') hrow p
  refine Capped.mono (slab_split hE ?_ (h₂ j hj hj' ⟨h',ht.2⟩ ht' r p)) hmax
  refine ((he'.mono hcost).add (ha.mono_measure hm) (by decide)).major ?_
  filter_upwards with z
  rw [sub_add_cancel]


end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
