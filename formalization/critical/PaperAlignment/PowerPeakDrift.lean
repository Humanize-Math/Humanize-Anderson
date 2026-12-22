import PaperAlignment.PowerSigmaSmall
import PaperAlignment.PowerPeakBridge
import PaperAlignment.PowerSigmaColumns
import PaperAlignment.PowerPeakSeen
import Critical.TransitArcGreenInnerStage
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
open MeanPath
variable {L R A M t ρ : ℝ} {w : Input} {s : Gauge W φ m B A} {j k : ℕ}
open Critical.Shield.Method.Vary.Gauge.Shot Alarm.OffBall


open Spatial.PulsePeak
open Spatial.Deep (Depth depth_pos)
variable [HeatRatio] [StandardBorelSpace Ω] [Nonempty Ω]
variable {rates : Contact.Rates} {e : TailRange} {ζ₀ : Depth}
variable {κ d D : ℝ} {x : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Shot.Backheat Board.Green
open RealAxis.HeatSymbol
local notation "H" => UnitTorusL2
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem dual_drift (q : Plan β) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B A : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {l : ℕ} (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l)
      {i : ℕ} (hi : i ≤ s.grid.k) (ht' : t ∈ s.grid.arc i),
      Alarm.Thermal.Slender t →
      ∀ {x y : UnitTorus} {R : ℝ}, 0 ≤ R → dist x y ≤ R/240 →
      ∀ {D : ℝ}, 0 ≤ D → ∀ {z z' : ℕ → Ω},
      (∀ u : UnitTorusDomain, Screen.Supported u (testing (R/5) x) →
        (Real.exp t)^2*‖s.potentialAt l w z (u:H)-s.potentialAt i w z' (u:H)‖ ≤ D*‖(u:H)‖) →
      let a := h.contact hl ht
      let b := h.contact hi ht'
      ∀ p : UnitTorus,
      entrySizeRatio a (p,y) (Real.exp t) z ≤ entrySizeRatio b (p,y) (Real.exp t) z' +
        C*(Real.exp (-(γ*(R/Real.exp t)))+D) := by
  have hc : 0 ≤ heatCost := by unfold heatCost; positivity
  obtain ⟨C,γ,hC,hγ,hf⟩ := Alarm.ratio_drift_shell q.beta hc
  have hc' := ratio_const_nonneg
  refine ⟨ratioConst*C+1,γ/5,by positivity,by positivity,?_⟩
  intro Ω _ P W φ B A m s w h l hl t ht i hi hti hs x y R hR hx D hD z z' he a b v
  let r := Real.exp t
  have hr : 0 < r := Real.exp_pos _
  have hy : a.S = r^2 := by change time (-t) = r^2;rw [time,neg_neg]
  have ht' : 0 < r^2*heatRatio := by have := heatRatio_pos; positivity
  let p := a.medium h.cube z rfl hy
  let p' := b.medium h.cube z' rfl hy
  have h₁ : Decay.Prepared p.U r heatCost := h.prior_prepared hl ht hr hy z
  have h₂ : Decay.Prepared p'.U r heatCost := h.prior_prepared hi hti hr hy z'
  let ρ := R/5/r
  have hρ : 0 ≤ ρ := by unfold ρ; positivity
  have hxy : dist x y ≤ ρ/48*r := by
    refine hx.trans_eq ?_
    unfold ρ
    field_simp
    ring
  have hh (u : UnitTorusDomain) (hu : Screen.Supported u (testing (ρ*r) x)) :
      r^2*‖p.U (u:H)-p'.U (u:H)‖ ≤ D*‖(u:H)‖ := by
    rw [show ρ*r = R/5 by unfold ρ;field_simp;ring] at hu
    have hu' := he u hu
    rw [h.potential,h.potential] at hu'
    exact hu'
  have hv : ‖a.G z (ratioSource a y) - b.G z' (ratioSource a y)‖ ≤
      C*r⁻¹^2*(Real.exp (-(γ*ρ))+D) := by
    rw [ratioSource_eq a (hQ := h.cube) rfl hy (ht:=ht') (by rw [hy]) y]
    exact hf hr hs.1 hs.2 ht' rfl h.cube p p' h₁ h₂ hρ hxy hD hh
  have ha : a.S ≤ 1 := by rw [hy];exact (pow_le_one₀ hr.le hs.1)
  have hu := ratio_source a ha v
  have hp := a.positive
  have heq : physicalHeatSmoothedKernel (ratioCold a) (a.field z) (v,y) -
      physicalHeatSmoothedKernel (ratioCold b) (b.field z') (v,y) =
      ⟪ratioSource a v,a.G z (ratioSource a y) - b.G z' (ratioSource a y)⟫_ℂ := by
    rw [Board.Green.marked_pairRatio,Board.Green.marked_pairRatio]
    change ⟪ratioSource a v,(a.G z-a.a.shortGreen a.s) (ratioSource a y)⟫_ℂ -
      ⟪ratioSource a v,(b.G z'-a.a.shortGreen a.s) (ratioSource a y)⟫_ℂ = _
    rw [← inner_sub_right,ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,
      sub_sub_sub_cancel_right]
  unfold entrySizeRatio
  refine (mul_le_mul_of_nonneg_left (norm_le_norm_add_norm_sub
    (physicalHeatSmoothedKernel (ratioCold b) (b.field z') (v,y))
    (physicalHeatSmoothedKernel (ratioCold a) (a.field z) (v,y))) (by positivity : 0 ≤ r^6)).trans ?_
  rw [mul_add,norm_sub_rev,heq,show γ/5*(R/Real.exp t) = γ*ρ by unfold ρ r;ring]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
    (mul_le_mul hu hv (norm_nonneg _) (by positivity))) (by positivity)).trans ?_)
  rw [hy]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (by positivity))
  exact le_of_eq (by field_simp;ring)
end Critical.Shield.Method.Vary.Gauge.Room
end

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
open MeanPath
variable {L R A M t ρ : ℝ} {w : Input} {s : Gauge W φ m B A} {j k : ℕ}
open Critical.Shield.Method.Vary.Gauge.Shot Alarm.OffBall


open Spatial.PulsePeak
open Spatial.Deep (Depth depth_pos)
variable [HeatRatio] [StandardBorelSpace Ω] [Nonempty Ω]
variable {rates : Contact.Rates} {e : TailRange} {ζ₀ : Depth}
variable {κ d D : ℝ} {x : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Board.Green Tangent Tangent.Cylindrical
open Metric

def nearTrigger (h : s.Room w) (j : ℕ) (p : UnitTorus) (M r : ℝ) :=
  {z | ∃ u : UnitTorus, dist u p ≤ M*r ∧ h.mask j z u ≠ 0}

omit [HeatRatio] [StandardBorelSpace Ω] [Nonempty Ω] in
theorem near_trigger_crop (h : s.Room w) (hj : j < s.grid.k)
    {H : ℝ} (hc : h.AllCells κ H) (hM : 0 < M) (p y : UnitTorus)
    {E : Set (ℕ → Ω)} (hE : MeasurableSet[(rawInfo W
      (closedBall y (κ*Real.sqrt (s.grid.t (j+1))))).space] E) :
    (ν₀).real (h.nearTrigger j p M (Real.sqrt (s.grid.t (j+1))) ∩ E) ≤
      (2*(M+2)+1)^4 * (Real.exp (-κ*A)*(ν₀).real E + Real.exp (-H*A)) := by
  classical
  let r := Real.sqrt (s.grid.t (j+1))
  let t := s.grid.tiles j
  let I₀ := Finset.univ.filter (fun i : Fin t.n => p ∈ ball (t.center i) ((M+2)*r))
  have hr : 0 < r := Real.sqrt_pos.mpr (s.grid.pos _)
  have hu : r ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,(s.grid.unit _ hj).trans_eq (one_pow _).symm⟩
  have hh : (I₀.card:ℝ) ≤ (2*(M+2)+1)^4 := by
    have hh := t.overlap hr hu (by positivity : 0 < M+2) p
    simp only [Set.indicator,Finset.sum_boole] at hh
    exact hh
  refine le_trans (b := (ν₀).real (⋃ i ∈ I₀, h.alarmCell j i ∩ E))
    (measureReal_mono ?_) ((measureReal_biUnion_finset_le _ _).trans ?_)
  · rintro z ⟨⟨u,hu,h₀⟩,hz⟩
    refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (t.label u),?_⟩) ⟨?_,hz⟩
    · have hn := t.near u
      rw [mem_ball]
      exact (dist_triangle _ u _).trans_lt ((add_le_add ((dist_comm _ _).le.trans hu) hn).trans_lt
        (by change M*r+r < (M+2)*r; linarith))
    · have he := m.active_eq W φ h.data.i s.grid B h.data.c h.data.kinetic h.symbol
        s.rolling_good.2.1.1 j (t.label u)
      apply he.subset
      rw [Method.active,Paint.active_iff]
      refine ⟨u,rfl,?_⟩
      rw [Rule.equation]
      exact h₀
  refine (Finset.sum_le_sum (fun i _ => show (ν₀).real (h.alarmCell j i ∩ E) ≤
     Real.exp (-κ*A)*(ν₀).real E + Real.exp (-H*A) from ?_)).trans ?_
  swap
  · rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hh (add_nonneg
      (mul_nonneg (Real.exp_pos _).le measureReal_nonneg) (Real.exp_pos _).le)
  rw [h.alarmCell_eq]
  exact hc j hj _ y E hE

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem right_trigger (q : Plan β) (hD : 0 < D) (hd : 0 < d) :
    ∃ M : ℝ, 0 < M ∧ ∀ {A : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {j : ℕ} (hj : j < s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc j)
      (ht' : t ∈ s.grid.arc (j+1)),
      Real.sqrt (s.grid.t (j+1)) = Real.exp t → Alarm.Thermal.Slender t →
      ∀ p : UnitTorus, {z | Hot (h.contact hj ht') z p (Real.exp t) D d} ⊆
        h.nearTrigger j p M (Real.exp t) ∪
        {z | Hot (h.contact hj.le ht) z p (Real.exp t) D (d/2)} := by
  obtain ⟨C,c,hC,hc,hf⟩ := dual_drift q
  have he := (Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc))).const_mul C
  rw [mul_zero] at he
  obtain ⟨L,hL,hcost⟩ := ((eventually_ge_atTop (240*D)).and
    (he.eventually (gt_mem_nhds (half_pos hd)))).exists
  have hl : 0 < L := lt_of_lt_of_le (by positivity) hL
  refine ⟨L/5+1,by positivity,?_⟩
  intro A m s w h j hj t ht ht' hr hs p z hz
  obtain ⟨e,h₁,h₂,h₃⟩ := hz
  by_cases hn : z ∈ h.nearTrigger j p (L/5+1) (Real.exp t)
  · exact .inl hn
  refine .inr ⟨e,h₁,h₂,?_⟩
  let r := Real.exp t
  have hp : 0 < r := Real.exp_pos _
  have hx : dist p e.2 ≤ L*r/240 := by
    refine (dist_comm _ _).le.trans (h₂.le.trans ?_)
    change D*r ≤ L*r/240
    linarith only [mul_le_mul_of_nonneg_right hL hp.le]
  have hv (u : UnitTorusDomain) (hu : Screen.Supported u (testing (L*r/5) p)) :
      r^2*‖s.potentialAt (j+1) w z (u:UV)-s.potentialAt j w z (u:UV)‖ ≤ 0*‖(u:UV)‖ := by
    have hu' : s.update j (h.mask j z) (u:UV) = 0 := by
      apply (insert_support s j _ hu).2
      intro a ha
      by_contra ht₀
      apply hn
      refine ⟨a,?_,ht₀⟩
      change dist a p ≤ L*r/5+Real.sqrt (s.grid.t (j+1)) at ha
      exact ha.trans_eq (by rw [hr];unfold r;ring)
    rw [h.evolve,ContinuousLinearMap.add_apply,hu',add_zero,sub_self,norm_zero,mul_zero,zero_mul]
  have h₄ := hf h hj ht' hj.le ht hs (by positivity : 0 ≤ L*r) hx le_rfl hv e.1
  have h₅ : C*(Real.exp (-(c*(L*r/Real.exp t)))+0) < d/2 := by
    rw [add_zero,show L*r/Real.exp t = L by unfold r;field_simp]
    exact hcost
  change d < entrySizeRatio (h.contact hj ht') (e.1,e.2) (Real.exp t) z at h₃
  change d/2 < entrySizeRatio (h.contact hj.le ht) (e.1,e.2) (Real.exp t) z
  exact lt_of_not_ge (fun hu => (not_le_of_gt h₃)
    (h₄.trans ((add_le_add hu h₅.le).trans_eq (add_halves d))))
end Critical.Shield.Method.Vary.Gauge.Room
end
