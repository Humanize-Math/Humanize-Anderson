import PaperAlignment.ShapeMasksCosts

noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance maskVaryMaskWeak : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


private theorem vary_weak_pair {w : ℕ → Window} {u y : ℕ × ℕ → UnitTorusL2}
    {K : ℝ} (hK : 0 ≤ K) (hu : ∀ᶠ p in rareIteratedLimit, ‖u p‖ ≤ K)
    (ht : ∀ g : RareWeakPDETest, Tendsto (fun p => ⟪u p,(w p.2).view.adjoint g.asLp⟫_ℝ)
      rareIteratedLimit (𝓝 0)) {f : EuclideanRealL2}
    (hy : Tendsto (fun p => y p-(w p.2).view.adjoint f) rareIteratedLimit (𝓝 0)) :
    Tendsto (fun p => ⟪u p,y p⟫_ℝ) rareIteratedLimit (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/3/(K+1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨k,hk⟩ := denseRange_rareWeakPDETest_asLp.exists_dist_lt f hd
  rw [dist_eq_norm] at hk
  filter_upwards [hu,Metric.tendsto_nhds.mp hy δ hd,
    Metric.tendsto_nhds.mp (ht k) (ε/3) (by positivity)] with p hp h' h''
  rw [dist_zero_right] at h' h'' ⊢
  let V := (w p.2).view.adjoint
  have he : y p = (y p - V f) + V (f-k.asLp) + V k.asLp := by
    rw [map_sub]
    abel
  have h₀ : ‖V (f-k.asLp)‖ < δ := ((w p.2).lift_norm _).trans_lt hk
  rw [he,inner_add_right,inner_add_right]
  refine (norm_add_le _ _).trans_lt ((add_le_add (norm_add_le _ _) le_rfl).trans_lt ?_)
  have ha := (norm_inner_le_norm (𝕜 := ℝ) (u p) (y p - V f)).trans
    (mul_le_mul hp h'.le (norm_nonneg _) hK)
  have hb := (norm_inner_le_norm (𝕜 := ℝ) (u p) (V (f-k.asLp))).trans
    (mul_le_mul hp h₀.le (norm_nonneg _) hK)
  have hc : δ*(K+1) = ε/3 := div_mul_cancel₀ _ (by positivity)
  change ‖⟪u p,V k.asLp⟫_ℝ‖ < ε/3 at h''
  linarith only [ha,hb,h'',hd,hc]

namespace Series
variable {x : Series v z} {a : TestingScale (windows v z)}

namespace Aligned

variable (b : x.Aligned d a) (hr : ∀ n, (v n).p.Origin W (χ n) L B)
include b hr

theorem vary_drift_bound (k : RareWeakPDETest) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ p in rareIteratedLimit, ‖x.drift d a k p‖ ≤ K := by
  let D := Medium.ceiling a.α (10*q.setup.δ)
  have hD : 0 ≤ D := Medium.ceiling_nonneg b.pos (mul_pos (by norm_num) q.setup.pos)
  refine ⟨D*‖k.asLp‖ + ‖k.asLp‖,by positivity,?_⟩
  filter_upwards [b.vary_size hr] with p hp
  rw [drift,← x.distorted_test]
  exact (norm_sub_le _ _).trans (add_le_add ((x.distorted d a false p).le_of_opNorm_le hp _)
    ((a.contract _ _).trans ((windows v z p.2).lift_norm _)))

theorem vary_weak_drift (hs : x.Vanishes d a) (k g : RareWeakPDETest) :
    Tendsto (fun p => ⟪x.drift d a k p,(windows v z p.2).view.adjoint g.asLp⟫_ℝ)
      rareIteratedLimit (𝓝 0) := by
  obtain ⟨K,hK,hb⟩ := b.vary_drift_bound hr k
  let E := TestingScale.energy g
  have ht := ((a.small.mul_const E).const_mul (4+a.α)).const_mul K
  rw [zero_mul,mul_zero,mul_zero] at ht
  apply (hs k g).congr_dist
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg)
    ((hb.and (iterated_second.eventually (a.ready g))).mono ?_) ht
  intro p h
  obtain ⟨h₀,u,hu,_,_,hD⟩ := h
  obtain ⟨G,hG,hk,_⟩ := (hr p.2).reference ((v p.2).j-(d+p.1))
  let r := (x.track p.2).medium (d+p.1)
  have hl := r.displacement b.pos.le hG (hk.trans (matrixKinetic_eq_heat hG)) (a.test k p) u
  have ha := b.pos
  have he : a.test g p = terminalSmoothing a.α ((x.track p.2).level (d+p.1)).s
      b.pos.le r.step.pos u := by
    rw [hu]
    unfold TestingScale.test TestingScale.S
    congr 1
    exact (by
      have hh {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s = t) :
          terminalSmoothing a.α s b.pos.le hs = terminalSmoothing a.α t b.pos.le ht := by
        subst s
        rfl
      exact hh _ _ (b.time p))
  rw [dist_comm,dist_eq_norm,scaled,he,b.time,← hu]
  refine hl.trans (mul_le_mul h₀ (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (mul_nonneg (by positivity) (mul_nonneg r.step.pos.le (norm_nonneg _))) hK)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hD (div_pos r.step.pos
    (windows v z p.2).pos).le)
  rw [← mul_assoc,div_mul_cancel₀ _ (windows v z p.2).pos.ne']

theorem vary_loss_zero (hs : x.Vanishes d a)
    (hj : Tendsto (fun n => (v n).j) atTop atTop) (hg : Matrices v)
    (f : EuclideanRealL2) (k : RareWeakPDETest) :
    Tendsto (x.loss d f a false k) rareIteratedLimit (𝓝 0) := by
  have ht : ∃ σ : ℝ, 0 < σ ∧ Tendsto
      (fun n => ((x.track n).level d).s/(v n).time) atTop (𝓝 σ) := by
    cases d with
    | zero => exact ⟨1,zero_lt_one,x.current⟩
    | succ i => exact ⟨x.scale i,x.positive i,x.ratio hj i⟩
  obtain ⟨σ,hσ,hτ⟩ := ht
  obtain ⟨K,hK,hb⟩ := b.vary_drift_bound hr k
  let G := rareEuclideanCorrection hσ (x.R d f)
  let Y (p : ℕ × ℕ) := (windows v z p.2).view.adjoint f -
    ((v p.2).time:ℂ) • (x.track p.2).l d f
  have hc := (x.vary_compact hr hg a d f (fun n => ((x.track n).level d).stage.pos)
    hσ hτ).comp iterated_second
  have hy : Tendsto (fun p => Y p-(windows v z p.2).view.adjoint (f-G))
      rareIteratedLimit (𝓝 0) := by
    have ht := hc.neg
    rw [neg_zero] at ht
    refine ht.congr' (.of_forall fun p => ?_)
    dsimp only [Function.comp_def,Y,G,Track.l]
    rw [map_sub,sub_sub_sub_cancel_left,Complex.coe_smul,neg_sub]
  exact (vary_weak_pair hK hb (b.vary_weak_drift hr hs k) hy).congr' (.of_forall fun p =>
    real_pair (x.drift d a k p) (Y p))

end Aligned
end Series
end Critical.Shield.Alarm
end

noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance maskVaryMaskVector : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}

namespace Series
variable {x : Series v z} {a : TestingScale (windows v z)}

namespace Aligned
variable (b : x.Aligned d a) (hr : ∀ n, (v n).p.Origin W (χ n) L B)

include b hr in
theorem vary_vector_bound (k : RareWeakPDETest)
    {j : ℕ} {σ : ℝ} (hs : 0 < σ)
    (ht : Tendsto (fun n => ((x.track n).level (d+j)).s/(v n).time) atTop (𝓝 σ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ‖x.vector d a k (j,n)‖ ≤ C := by
  let D := 10*q.setup.δ
  let C := (Medium.ceiling a.α D+1)*(2*(1+a.α⁻¹)+1)
  have hd : 0 < D := mul_pos (by norm_num) q.setup.pos
  have hD := Medium.ceiling_nonneg b.pos hd
  have ha := b.pos
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C*‖k.asLp‖/(σ/2),by positivity,?_⟩
  filter_upwards [ht.eventually (lt_mem_nhds (half_lt_self hs)),
    a.vanishing.eventually (gt_mem_nhds zero_lt_one)] with n hn hm
  let r := (x.track n).medium (d+j)
  obtain ⟨G,hG,hk,_⟩ := (hr n).reference ((v n).j-(d+j))
  let u := (windows v z n).view.adjoint k.asLp
  have ht' : 0 < (v n).time := (windows v z n).pos
  have hh := r.tested_norm hG (hk.trans (matrixKinetic_eq_heat hG)) hd b.pos
    (((x.track n).prior (d+j)).trans hm.le) u
  rw [le_div_iff₀ (half_pos hs),vector,TestingScale.test,b.heat,norm_smul,
    Real.norm_of_nonneg ht'.le,mul_right_comm]
  have hr' := (le_div_iff₀ ht').mp hn.le
  rw [mul_comm (v n).time]
  exact (mul_le_mul_of_nonneg_right hr' (norm_nonneg _)).trans (hh.trans
    (mul_le_mul_of_nonneg_left ((windows v z n).lift_norm _) hC))

end Aligned
end Series
end Critical.Shield.Alarm
end

noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance maskVaryMaskRelative : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


namespace Series
variable (x : Series v z)

theorem vary_compensated (hr : ∀ n, (v n).p.Origin W (χ n) L B)
    (a : TestingScale (windows v z))
    {G : ℕ → KineticMatrix} (hg : ∀ n, matrixCube (G n) (1/8))
    (hn : Tendsto G atTop (𝓝 1)) (hα : a.α ≤ 1/4) (d : ℕ) (f : EuclideanRealL2)
    {s : ℕ → ℝ} {σ : ℝ} (hs : ∀ n, 0 < s n) (hp : 0 < σ)
    (ht : Tendsto (fun n => s n/(v n).time) atTop (𝓝 σ)) :
    Tendsto (fun n => Compensate.op (hg n) (hs n) hα ((x.track n).u d f) -
      (windows v z n).view.adjoint (rareEuclideanHeatAtTime ((1-a.α)*σ) (x.R d f))) atTop
      (𝓝 0) := by
  have hγ : 0 < 1-a.α := by linarith only [hα]
  have hc := Window.heat_compact a.period hs hp hγ ht
    (fun n => (x.track n).u_real (hr n) d f) (x.bound d f)
    (fun k => (x.limits d).weak k f) (fun _ => x.vary_tight hr (small_radius a) f d)
  obtain ⟨e,he,hh⟩ := cube_error hn
  have hs' : Tendsto s atTop (𝓝 0) := by
    have hu := ht.mul a.vanishing
    rw [mul_zero] at hu
    exact hu.congr' (.of_forall fun n => div_mul_cancel₀ _ (windows v z n).pos.ne')
  have hm := (hs'.add (he.const_mul 16)).mul_const ((10*q.setup.δ)⁻¹*‖f‖)
  rw [mul_zero,add_zero,zero_mul] at hm
  refine hc.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hm)
  rw [dist_comm,dist_eq_norm,sub_sub_sub_cancel_right,← ContinuousLinearMap.sub_apply]
  have h := Compensate.op_bound (hg n) (hs n) hα (hh n).1 (hh n).2
  exact ((Compensate.op (hg n) (hs n) hα -
    terminalSmoothing (1-a.α) (s n) hγ.le (hs n)).le_of_opNorm_le h _).trans
    (mul_le_mul_of_nonneg_left (x.bound d f n) ((norm_nonneg _).trans h))

end Series
end Critical.Shield.Alarm
end

noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance maskVaryMaskPhysicalPair : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


namespace Series
variable {x : Series v z} {a : TestingScale (windows v z)}
    {k : RareWeakPDETest} {w : ℕ → EuclideanRealL2}

namespace Aligned

variable (b : x.Aligned d a) (hr : ∀ n, (v n).p.Origin W (χ n) L B)
    (hj : Tendsto (fun n => (v n).j) atTop atTop) (hg : Matrices v)

include b hr hj hg in
theorem vary_bulk_fixed (hα : a.α ≤ 1/4) (f : EuclideanRealL2) (hw : x.WeakField d a k w)
    (j : ℕ) :
    Tendsto (fun n => x.bulk d f a false k (j,n)) atTop
      (𝓝 ⟪w j,rareEuclideanHeatAtTime ((1-a.α)*(x.radii d j)^2) (x.R d f)⟫_ℝ) := by
  obtain ⟨G,hG,hn,ha⟩ := hg
  rw [radii_square]
  let g := rareEuclideanHeatAtTime ((1-a.α)*x.depth (d+j)) (x.R d f)
  have ht := x.depth_limit hj (d+j)
  obtain ⟨C,hC,hb⟩ := b.vary_vector_bound hr k (x.depth_pos _) ht
  have hs (n : ℕ) := ((x.track n).level (d+j)).stage.pos
  have hu := x.vary_compensated hr a hG hn hα d f hs (x.depth_pos _) ht
  have hy := hu.norm.const_mul C
  rw [norm_zero,mul_zero] at hy
  refine (hw j g).congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (hb.mono fun n h => ?_) hy)
  rw [dist_comm,dist_eq_norm,b.bulk_eq _ (ha n) hα,seen_inner,← inner_sub_right]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

end Aligned
end Series
end Critical.Shield.Alarm
end

noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance maskVaryMaskExterior : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}



open Mass Method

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

namespace Series.Aligned
variable {x : Series v z} {a : TestingScale (windows v z)}

theorem vary_exterior (b : x.Aligned d a) (hr : ∀ n, (v n).p.Origin W (χ n) L B)
    (k : RareWeakPDETest) :
    ∃ c : Lens, (∀ y, k.value y*c.cut y = k.value y) ∧ Tendsto (fun p =>
      let t := (v p.2).time
      let T := t • (a.S p (((x.track p.2).medium (d+p.1)).effective (a.test k p)))
      T - (v p.2).localizer c T) rareIteratedLimit (𝓝 0) := by
  obtain ⟨c,A,M,_,hM,hk,hc⟩ := mask_lens k
  have hd : 0 < 10*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  have hα := b.pos
  obtain ⟨C,γ,hC,hγ,h⟩ := tested hα hd
  obtain ⟨D,hD⟩ := spatial_cost (show 0 < γ/4 by positivity)
  have he := a.small.sqrt.const_mul (C*M*D*Real.sqrt D/(γ/4))
  rw [Real.sqrt_zero,mul_zero] at he
  have ht := a.vanishing.sqrt
  rw [Real.sqrt_zero] at ht
  have ht' := ht.const_mul (2*Real.pi)
  rw [mul_zero] at ht'
  have hu := a.vanishing.const_mul (4*a.α)
  rw [mul_zero] at hu
  refine ⟨c,hk,?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [iterated_second.eventually (a.period.eventually hc),
    iterated_second.eventually (ht.eventually (ge_mem_nhds zero_lt_one)),
    iterated_second.eventually (ht'.eventually (ge_mem_nhds zero_lt_one)),
    iterated_second.eventually (hu.eventually (ge_mem_nhds zero_lt_one))]
    with p hc' h₁ h₂ h₃
  let i := d+p.1
  let n := p.2
  let t := x.track n
  let r := windows v z n
  let w := Real.sqrt (a.τ p)
  let m₀ := t.medium i
  have hw : 0 < w := Real.sqrt_pos.mpr (a.positive p)
  have he' : (t.level i).s = w^2 :=
    (b.time p).symm.trans (Real.sq_sqrt (a.positive p).le).symm
  have hy : a.τ p ≤ r.t := (b.time p).le.trans (t.prior i)
  have hl : w ≤ Real.sqrt r.t := Real.sqrt_le_sqrt hy
  have hj : (v n).j-i < (v n).p.r.k := (Nat.sub_le _ _).trans_lt (v n).inside
  obtain ⟨G,hG,hD',hA⟩ := (hr n).represent ((v n).j-i)
  have hU : Decay.Prepared m₀.U w heatCost := (hr n).prepared hj (z n) hw
    ((((v n).p.r.step _ hj).1.trans_eq (t.medium_time i).symm).trans_eq he')
  have hs := mul_pos hα (a.positive p)
  have hs' : a.α*a.τ p = a.α*w^2 := congrArg (a.α*·) (Real.sq_sqrt (a.positive p).le).symm
  have ht₀ : 4*(a.α*a.τ p) ≤ 1 := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hy (by positivity)).trans h₃
  have hK := h hw (hl.trans h₁)
    ((mul_le_mul_of_nonneg_left hl (by positivity)).trans h₂) hs hs' ht₀ hG m₀ hA hD' he' hU
  have hf := exterior_response hw hγ hD r.pos hM hC (Real.sqrt_pos.mpr r.pos)
    hs m₀.effective (r.view.adjoint k.asLp) (c.onTorus (Real.sqrt r.t) r.z)
    (c.torus_range _ _) hK (hc' r rfl)
  simp only [TestingScale.test,TestingScale.S,terminalSmoothing_eq_torusFourierHeat,
    Real.sqrt_div (a.positive p).le]
  exact hf

end Series.Aligned
end Critical.Shield.Alarm
end

noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance maskVaryMaskContinuum : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


namespace Series
variable {x : Series v z} {a : TestingScale (windows v z)}
    {k : RareWeakPDETest} {w : ℕ → EuclideanRealL2}

theorem WeakField.vary_tail (hw : x.WeakField d a k w) (b : x.Aligned d a)
    (hr : ∀ n, (v n).p.Origin W (χ n) L B) :
    ∃ c : Lens, (∀ y, k.value y*c.cut y = k.value y) ∧
      Tendsto (fun j => w j-c.act (w j)) atTop (𝓝 0) := by
  obtain ⟨c,hc,he⟩ := b.vary_exterior hr k
  let T := x.vector d a k
  have ht : Tendsto (fun p => T p - (v p.2).localizer c (T p)) rareIteratedLimit (𝓝 0) := he
  refine ⟨c,hc,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  have hl := (small_radius a).mul_const (c.width+1)
  rw [zero_mul] at hl
  filter_upwards [Filter.eventually_curry_iff.mp
    (Metric.tendsto_nhds.mp ht _ (half_pos hε))] with j hj
  rw [dist_zero_right]
  let g := w j-c.act (w j)
  have hy : Tendsto (fun n => ⟪x.seen d a k (j,n)-c.act (x.seen d a k (j,n)),g⟫_ℝ)
      atTop (𝓝 (‖g‖^2)) := by
    have he : ‖g‖^2 = ⟪w j,g⟫_ℝ - ⟪w j,c.act g⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq,← c.symmetric,← inner_sub_left]
    rw [he]
    simp_rw [inner_sub_left,c.symmetric]
    exact (hw j g).sub (hw j (c.act g))
  have hz : ‖g‖^2 ≤ ε/2*‖g‖ := by
    apply le_of_tendsto hy
    filter_upwards [hj,hl.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with n hn hh
    let r := windows v z n
    letI : Fact (0 < r.L) := ⟨r.lpos⟩
    rw [dist_zero_right] at hn
    have h : r.L⁻¹ = (v n).radius := inv_inv _
    have hv := c.chart_mul r.z r.L (by rw [h]; exact hh) (T (j,n))
    rw [h] at hv
    have h₀ : r.view ((v n).localizer c (T (j,n))) = c.act (x.seen d a k (j,n)) := hv
    refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_
      (norm_nonneg _))
    rw [← h₀,seen,← map_sub]
    exact (chart_le r.z r.L _).trans hn.le
  rcases (norm_nonneg g).eq_or_lt with hg|hg
  · exact hg.symm.trans_lt hε
  rw [sq] at hz
  exact (le_of_mul_le_mul_right hz hg).trans_lt (half_lt_self hε)

theorem Aligned.vary_bulk (b : x.Aligned d a) (hr : ∀ n, (v n).p.Origin W (χ n) L B)
    (hj : Tendsto (fun n => (v n).j) atTop atTop) (hg : Matrices v)
    (hl : Tendsto (length v) atTop atTop) (hα : a.α ≤ 1/4) (hf : x.Fields d a h)
    (f : EuclideanRealL2) (k : RareWeakPDETest) :
    Tendsto (x.bulk d f a false k) rareIteratedLimit (𝓝 (∫ y, h y*k.value y*(x.R d f) y)) := by
  obtain ⟨w,hw,hh⟩ := hf k
  obtain ⟨c,hc,ht⟩ := hw.vary_tail b hr
  obtain ⟨ω,C,hω,hω',hC,hM,_⟩ := x.vary_morrey_uniform hr hl d f
  have he := hh.moving (x.radii_pos d) (inv_nonneg.mpr (shrink_pos q).le)
    (shrink_pos q) (shrink_lt q) (x.radii_small d) b.pos.le (by linarith only [hα])
    hω (by linarith only [hω']) hC hM c hc ht
  exact tendsto_rareIteratedLimit_of_fixed_limits (b.vary_bulk_fixed hr hj hg hα f hw) he

def Aligned.vary_moving (b : x.Aligned d a) (hr : ∀ n, (v n).p.Origin W (χ n) L B)
    (hj : Tendsto (fun n => (v n).j) atTop atTop) (hg : Matrices v)
    (sp : Sparse W v z) (hα : a.α ≤ 1/4) (hf : x.Fields d a h)
    (f : EuclideanRealL2) : x.Moving d f a false h where
  toMobile := b.vary_mobile hr
  strong := b.vary_strong hr hg hj (x.vary_charges hr sp hj d f)
  potential := b.vary_bulk hr hj hg sp.large hα hf f
  defect := b.vary_loss_zero hr (weak_vanishes hf) hj hg f
  bound := b.vary_costs hr sp hj f

end Series
end Critical.Shield.Alarm
end
