import PaperAlignment.ShapeHighSplit

/-! Pass the delayed tests to products by smoothing at the earlier radius and controlling the complement of the local test. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeHighSmearsN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {χ : ℕ → UnitTorusMollifier}
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}


namespace Voyage
variable (a : Voyage v W χ L B J rates e K)
    (ω : ℕ → Space Ω) {h : EuclideanRealL2}

def radii (d : ℕ) := Real.sqrt (a.depth d)

theorem radii_pos (d : ℕ) : 0 < a.radii d := Real.sqrt_pos.mpr (a.depth_pos _)

theorem radii_square (d : ℕ) : a.radii d ^ 2 = a.depth d := Real.sq_sqrt (a.depth_pos _).le

theorem radii_small (d : ℕ) : a.radii d ≤ 1*Alarm.shrink q^d := by
  rw [one_mul]
  refine le_of_sq_le_sq ?_ (pow_nonneg (shrink_pos q).le _)
  rw [radii_square,depth,← pow_mul,Nat.mul_comm d,pow_mul,shrink_sq,inv_pow,div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (pow_nonneg
    (add_pos zero_lt_one q.setup.ratio).le _)) a.pos.2

def vector (k : RareWeakPDETest) (p : ℕ × ℕ) : UnitTorusL2 :=
  radiusTime (v p.2).x • (a.testing ω).S p
    ((a.medium ω p).effective ((a.testing ω).test k p))

def seen (k : RareWeakPDETest) (p : ℕ × ℕ) : EuclideanRealL2 :=
  ((v p.2).window (ω p.2)).view (a.vector ω k p)

def WeakField (k : RareWeakPDETest) (w : ℕ → EuclideanRealL2) : Prop :=
  ∀ j g, Tendsto (fun n => ⟪a.seen ω k (j,n),g⟫_ℝ) atTop (𝓝 ⟪w j,g⟫_ℝ)

def Fields (h : EuclideanRealL2) : Prop :=
  ∀ k, ∃ w, a.WeakField ω k w ∧ Smears k h w a.radii (1/8)

theorem seen_inner (k : RareWeakPDETest) (p : ℕ × ℕ) (g : EuclideanRealL2) :
    ⟪a.seen ω k p,g⟫_ℝ =
      ⟪a.vector ω k p,((v p.2).window (ω p.2)).view.adjoint g⟫_ℝ :=
  (ContinuousLinearMap.adjoint_inner_right _ _ _).symm

theorem scaled_eq (k g : RareWeakPDETest) (p : ℕ × ℕ) :
    a.scaled ω k g p = (v p.2).pastTime p.1 / radiusTime (v p.2).x *
      ⟪a.seen ω k p,g.asLp⟫_ℝ := by
  have ht := Mass.pos (v p.2).x
  rw [seen_inner,vector,real_inner_smul_left,← mul_assoc,div_mul_cancel₀ _ ht.ne',
    real_pair,TestingScale.S,terminalSmoothing_inner_symmetric,Medium.symm_eff]
  rfl

theorem weak_vanishes (hf : a.Fields ω h) : a.Vanishes ω := by
  intro k g
  obtain ⟨w,hh,hk⟩ := hf k
  have he := hk.fixed a.radii_pos zero_le_one (shrink_pos q) (shrink_lt q) a.radii_small g
  have h₀ : Tendsto (fun p => ⟪a.seen ω k p,g.asLp⟫_ℝ) rareIteratedLimit
      (𝓝 (∫ y, h y*k.value y*g.asLp y)) :=
    tendsto_rareIteratedLimit_of_fixed_limits (b := fun j => ⟪w j,g.asLp⟫_ℝ)
      (fun j => hh j g.asLp) he
  have ht := (a.testing ω).small.mul h₀
  rw [zero_mul] at ht
  exact ht.congr' (.of_forall fun p => (a.scaled_eq ω k g p).symm)

theorem vector_bound (k : RareWeakPDETest) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ‖a.vector ω k (d,n)‖ ≤ C := by
  let D := 10*q.setup.δ
  let α : ℝ := 1/8
  let C := (Medium.ceiling α D+1)*(2*(1+α⁻¹)+1)
  have hd : 0 < D := mul_pos (by norm_num) q.setup.pos
  have ha : 0 < α := by unfold α; norm_num
  have hD := Medium.ceiling_nonneg ha hd
  have hC : 0 ≤ C := by unfold C; positivity
  have hs := a.depth_pos d
  refine ⟨C*‖k.asLp‖/(a.depth d/2),by positivity,?_⟩
  filter_upwards [(a.ratio d).eventually (lt_mem_nhds (half_lt_self hs))] with n hn
  let r := a.medium ω (d,n)
  obtain ⟨G,hG,hk,_⟩ := (a.valid n).record.origin.reference ((v n).prev d)
  let w := (v n).window (ω n)
  have ht := Mass.pos (v n).x
  have hh := r.tested_norm hG (hk.trans (matrixKinetic_eq_heat hG)) hd ha
    (a.prior n d) (w.view.adjoint k.asLp)
  rw [le_div_iff₀ (half_pos hs),vector,norm_smul,Real.norm_of_nonneg ht.le,
    mul_right_comm,mul_comm (radiusTime (v n).x)]
  have hr := (le_div_iff₀ ht).mp hn.le
  exact (mul_le_mul_of_nonneg_right hr (norm_nonneg _)).trans (hh.trans
    (mul_le_mul_of_nonneg_left (w.lift_norm _) hC))

end Voyage
end PointCut.Look
end Critical.Shield.Method
end

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeHighBulkN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {χ : ℕ → UnitTorusMollifier}
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}


namespace Voyage
variable (a : Voyage v W χ L B J rates e K)
    (ω : ℕ → Space Ω) {R : Point.High.Inverse}

theorem bulk_eq {G : KineticMatrix} {hG : matrixCube G (1/8)} (p : ℕ × ℕ)
    (ha : (v p.2).a.a = matrixHeat G hG) (k : RareWeakPDETest) (f : EuclideanRealL2) :
    a.bulk ω k f p = ⟪a.vector ω k p,Compensate.op hG ((a.testing ω).positive p)
      (by norm_num : (1:ℝ)/8 ≤ 1/4) ((v p.2).solution (ω p.2) f)⟫_ℝ := by
  let r := a.testing ω
  rw [vector,real_inner_smul_left,real_pair,TestingScale.S,terminalSmoothing_inner_symmetric,
    Medium.symm_eff]
  let u := (v p.2).solution (ω p.2) f
  let T := Compensate.op hG (r.positive p) (by norm_num : (1:ℝ)/8 ≤ 1/4) u
  have he : terminalSmoothing r.α (r.τ p) r.nonnegative (r.positive p) T =
      Mass.heat (v p.2).a.a ((v p.2).pastTime p.1) u := by
    rw [ha]
    exact (Compensate.factor hG (r.positive p) (by norm_num : (1:ℝ)/8 ≤ 1/4) r.nonnegative u).symm
  unfold T r u at he
  rw [he]
  rfl

theorem compensated (hl : Limits v ω R)
    {G : ℕ → KineticMatrix} (hg : ∀ n, matrixCube (G n) (1/8))
    (hn : Tendsto G atTop (𝓝 1)) (k : ℕ) (f : EuclideanRealL2) :
    Tendsto (fun n => Compensate.op (hg n) ((a.testing ω).positive (k,n))
      (by norm_num : (1:ℝ)/8 ≤ 1/4) ((v n).solution (ω n) f) -
      ((v n).window (ω n)).view.adjoint
        (rareEuclideanHeatAtTime ((1-1/8)*a.depth k) (R f))) atTop (𝓝 0) := by
  let r := a.testing ω
  let s n := (v n).pastTime k
  let w n := (v n).window (ω n)
  have hs (n) : 0 < s n := r.positive (k,n)
  have ht := a.ratio k
  have hγ : 0 < (1:ℝ)-1/8 := by norm_num
  have hα : (1:ℝ)/8 ≤ 1/4 := by norm_num
  have hb (n) : ‖(v n).solution (ω n) f‖ ≤ β⁻¹*‖f‖ := (a.valid n).bound (ω n) f
  have hc := Window.heat_compact (w := w) r.period hs (a.depth_pos _) hγ ht
    (fun n => (a.valid n).response_real (ω n) f) hb (hl.vary_response a.valid f)
    (fun _ => vary_tight a.valid a.large ω f)
  obtain ⟨e,he,hh⟩ := cube_error hn
  have hs' : Tendsto s atTop (𝓝 0) := by
    have hu := ht.mul r.vanishing
    rw [mul_zero] at hu
    exact hu.congr' (.of_forall fun n => div_mul_cancel₀ _ (w n).pos.ne')
  have hm := (hs'.add (he.const_mul 16)).mul_const (β⁻¹*‖f‖)
  rw [mul_zero,add_zero,zero_mul] at hm
  refine hc.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hm)
  rw [dist_comm,dist_eq_norm,sub_sub_sub_cancel_right]
  have h := Compensate.op_bound (hg n) (hs n) hα (hh n).1 (hh n).2
  exact ((Compensate.op (hg n) (hs n) hα -
    terminalSmoothing (1-1/8) (s n) hγ.le (hs n)).le_of_opNorm_le h _).trans
    (mul_le_mul_of_nonneg_left (hb n) ((norm_nonneg _).trans h))

theorem bulk_fixed (hl : Limits v ω R) (k : RareWeakPDETest) (f : EuclideanRealL2)
    {w : ℕ → EuclideanRealL2} (hw : a.WeakField ω k w) (j : ℕ) :
    Tendsto (fun n => a.bulk ω k f (j,n)) atTop
      (𝓝 ⟪w j,rareEuclideanHeatAtTime ((1-1/8)*(a.radii j)^2) (R f)⟫_ℝ) := by
  obtain ⟨G,hG,hn,ha⟩ := vary_matrices a.valid a.large
  rw [radii_square]
  let g := rareEuclideanHeatAtTime ((1-1/8)*a.depth j) (R f)
  obtain ⟨C,hC,hb⟩ := a.vector_bound ω k j
  have hu := a.compensated ω hl hG hn j f
  have hy := hu.norm.const_mul C
  rw [norm_zero,mul_zero] at hy
  refine (hw j g).congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (hb.mono fun n h => ?_) hy)
  rw [dist_comm,dist_eq_norm,a.bulk_eq _ _ (ha n),seen_inner,← inner_sub_right]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

end Voyage
end PointCut.Look
end Critical.Shield.Method
end

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeHighExteriorN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {χ : ℕ → UnitTorusMollifier}
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}


namespace Voyage
variable (a : Voyage v W χ L B J rates e K)
    (ω : ℕ → Space Ω)

private theorem tested {α δ : ℝ} (ha : 0 < α) (hd : 0 < δ) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {t : ℝ} (ht : 0 < t), t = α*w^2 → 4*t ≤ 1 →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
        {A : RealAxis.HeatSymbol} {D : Kinetic} {s : ℝ} (p : Medium A D s δ),
      A = matrixHeat G hG → D = matrixKinetic G hG → s = w^2 →
      Decay.Prepared p.U w heatCost → ∀ (x y : UnitTorus),
        ‖physicalHeatSmoothedKernel ht p.effective (x,y)‖ ≤
          C / w^6 * Real.exp (-γ*(dist x y/w)) := by
  obtain ⟨C,γ,hc,hγ,h⟩ := kernel_exponential ha hd (B := heatCost) (by unfold heatCost; positivity)
  refine ⟨C,γ,hc,hγ,?_⟩
  intro w hw hu hπ t ht he hs G hG A D s p hA hD hw'
  subst A D s
  exact h hw hu hπ ht he hs hG p


theorem exterior (k : RareWeakPDETest) :
    ∃ c : Lens, (∀ y, k.value y*c.cut y = k.value y) ∧ Tendsto (fun p =>
      a.vector ω k p - (v p.2).localizer c (a.vector ω k p)) rareIteratedLimit (𝓝 0) := by
  let d := a.testing ω
  obtain ⟨c,A,M,_,hM,hk,hc⟩ := mask_lens k
  have hd : 0 < 10*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  have hα : 0 < d.α := by change 0 < (1:ℝ)/8; norm_num
  obtain ⟨C,γ,hC,hγ,h⟩ := tested hα hd
  obtain ⟨D,hD⟩ := spatial_cost (show 0 < γ/4 by positivity)
  have he := d.small.sqrt.const_mul (C*M*D*Real.sqrt D/(γ/4))
  rw [Real.sqrt_zero,mul_zero] at he
  have ht := d.vanishing.sqrt
  rw [Real.sqrt_zero] at ht
  have ht' := ht.const_mul (2*Real.pi)
  rw [mul_zero] at ht'
  have hu := d.vanishing.const_mul (4*d.α)
  rw [mul_zero] at hu
  refine ⟨c,hk,?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [iterated_second.eventually (d.period.eventually hc),
    iterated_second.eventually (ht.eventually (ge_mem_nhds zero_lt_one)),
    iterated_second.eventually (ht'.eventually (ge_mem_nhds zero_lt_one)),
    iterated_second.eventually (hu.eventually (ge_mem_nhds zero_lt_one))]
    with p hc' h₁ h₂ h₃
  let i := p.1
  let n := p.2
  let b := v n
  let r := b.window (ω n)
  let w := Real.sqrt (d.τ p)
  let m₀ := a.medium ω p
  have hw : 0 < w := Real.sqrt_pos.mpr (d.positive p)
  have he' : b.pastTime i = w^2 := (Real.sq_sqrt (d.positive p).le).symm
  have hy : d.τ p ≤ r.t := (b.a.r.increasing (a.earlier n i) (a.valid n).level).trans
    (a.valid n).times.1
  have hl : w ≤ Real.sqrt r.t := Real.sqrt_le_sqrt hy
  have hj : b.prev i < b.a.r.k := a.earlier_mesh n i
  obtain ⟨G,hG,hD',hA⟩ := (a.valid n).record.origin.represent (b.prev i)
  have hU : Decay.Prepared m₀.U w heatCost := (a.valid n).record.origin.prepared hj (ω n) hw
    ((b.a.r.step _ hj).1.trans_eq he')
  have hs := mul_pos hα (d.positive p)
  have hs' : d.α*d.τ p = d.α*w^2 := congrArg (d.α*·) (Real.sq_sqrt (d.positive p).le).symm
  have ht₀ : 4*(d.α*d.τ p) ≤ 1 := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hy (by positivity)).trans h₃
  have hK := h hw (hl.trans h₁)
    ((mul_le_mul_of_nonneg_left hl (by positivity)).trans h₂) hs hs' ht₀ hG m₀ hA hD' he' hU
  have hf := exterior_response hw hγ hD r.pos hM hC (Real.sqrt_pos.mpr r.pos)
    hs m₀.effective (r.view.adjoint k.asLp) (c.onTorus (Real.sqrt r.t) r.z)
    (c.torus_range _ _) hK (hc' r rfl)
  have hr : Real.sqrt r.t = Real.exp (v n).x := Real.sqrt_sq (Real.exp_pos _).le
  rw [hr] at hf
  simp only [vector,TestingScale.test,TestingScale.S,terminalSmoothing_eq_torusFourierHeat,
    Real.sqrt_div (d.positive p).le]
  rw [hr]
  exact hf

end Voyage
end PointCut.Look
end Critical.Shield.Method
end

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeHighTestedN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {χ : ℕ → UnitTorusMollifier}
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}


namespace Voyage
variable (a : Voyage v W χ L B J rates e K)
    (ω : ℕ → Space Ω) {R : Point.High.Inverse} {h : EuclideanRealL2}

theorem tail (k : RareWeakPDETest) {w : ℕ → EuclideanRealL2} (hw : a.WeakField ω k w) :
    ∃ c : Lens, (∀ y, k.value y*c.cut y = k.value y) ∧
      Tendsto (fun j => w j-c.act (w j)) atTop (𝓝 0) := by
  obtain ⟨c,hc,he⟩ := a.exterior ω k
  let T := a.vector ω k
  have ht : Tendsto (fun p => T p - (v p.2).localizer c (T p)) rareIteratedLimit (𝓝 0) := he
  refine ⟨c,hc,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  have hl := (Look.vary_radii a.valid a.large ω).mul_const (c.width+1)
  rw [zero_mul] at hl
  filter_upwards [Filter.eventually_curry_iff.mp
    (Metric.tendsto_nhds.mp ht _ (half_pos hε))] with j hj
  rw [dist_zero_right]
  let g := w j-c.act (w j)
  have hy : Tendsto (fun n => ⟪a.seen ω k (j,n)-c.act (a.seen ω k (j,n)),g⟫_ℝ)
      atTop (𝓝 (‖g‖^2)) := by
    have he : ‖g‖^2 = ⟪w j,g⟫_ℝ - ⟪w j,c.act g⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq,← c.symmetric,← inner_sub_left]
    rw [he]
    simp_rw [inner_sub_left,c.symmetric]
    exact (hw j g).sub (hw j (c.act g))
  have hz : ‖g‖^2 ≤ ε/2*‖g‖ := by
    apply le_of_tendsto hy
    filter_upwards [hj,hl.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with n hn hh
    let r := (v n).window (ω n)
    letI : Fact (0 < r.L) := ⟨r.lpos⟩
    rw [dist_zero_right] at hn
    have h : r.L⁻¹ = Real.exp (v n).x := by rw [show r.L = _ from length_eq _ _,inv_inv]
    have hv := c.chart_mul r.z r.L (by rw [h]; exact hh) (T (j,n))
    rw [h] at hv
    have h₀ : r.view ((v n).localizer c (T (j,n))) = c.act (a.seen ω k (j,n)) := hv
    refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_
      (norm_nonneg _))
    rw [← h₀,seen,← map_sub]
    exact (chart_le r.z r.L _).trans hn.le
  rcases (norm_nonneg g).eq_or_lt with hg|hg
  · exact hg.symm.trans_lt hε
  rw [sq] at hz
  exact (le_of_mul_le_mul_right hz hg).trans_lt (half_lt_self hε)



theorem bulk_limit (hl : Limits v ω R) (hf : a.Fields ω h)
    (f : EuclideanRealL2) (k : RareWeakPDETest) :
    Tendsto (a.bulk ω k f) rareIteratedLimit (𝓝 (∫ y, h y*k.value y*(R f) y)) := by
  obtain ⟨w,hw,hh⟩ := hf k
  obtain ⟨c,hc,ht⟩ := a.tail ω k hw
  obtain ⟨r,C,hr,hr',hC,hM⟩ := hl.vary_morrey a.valid a.large f
  have he := hh.moving a.radii_pos zero_le_one
    (shrink_pos q) (shrink_lt q) a.radii_small (by norm_num) (by norm_num)
    hr hr' hC (fun y _ => hM y) c hc ht
  exact tendsto_rareIteratedLimit_of_fixed_limits (a.bulk_fixed ω hl k f hw) he

theorem products (hl : Limits v ω R) (hf : a.Fields ω h)
    (hz : ∀ᶠ n in atTop, ω n ∉ (v n).alarms) : Products v ω h R := by
  intro f
  refine ⟨a.testing ω,fun k => ?_⟩
  have hh := ((a.bulk_limit ω hl hf f.asLp k).add
    (a.loss_zero ω hl (a.weak_vanishes ω hf) k f.asLp)).sub (a.moved_zero ω hz k f.asLp)
  rw [add_zero,sub_zero] at hh
  exact hh.congr fun p => (a.split ω k f.asLp p).symm

end Voyage
end PointCut.Look
end Critical.Shield.Method
end
