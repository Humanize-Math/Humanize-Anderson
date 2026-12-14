import FixedMass.TalentiCore
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Continuous families of one-dimensional increasing rearrangements on compact
intervals. Only the derivative in the transported coordinate is required. -/

open Filter MeasureTheory Set
open scoped Topology

noncomputable section
namespace FixedMass

variable {X : Type*} [TopologicalSpace X] {R S : ℝ}

theorem talentiLineIntegral_eq_interval (hR : 0 < R) (u : ℝ → ℝ) :
    (∫ t, u t ∂talentiLineMeasure R) = ∫ t in (-R)..R, u t := by
  rw [talentiLineMeasure, talentiSeg, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (neg_le_self hR.le)]

private def talentiPrim (R : ℝ) (f : X × ℝ → ℝ) (p : X × ℝ) : ℝ :=
  ∫ t in (-R)..p.2, f (p.1,t)

private theorem talentiPrim_continuous (R : ℝ) (f : X × ℝ → ℝ) (hf : Continuous f) :
    Continuous (talentiPrim R f) :=
  intervalIntegral.continuous_parametric_primitive_of_continuous
    (f := fun x t ↦ f (x,t)) (μ := volume) (a₀ := -R) hf

private theorem talentiPrim_deriv (R : ℝ) (f : X × ℝ → ℝ) (hf : Continuous f) (x : X) (t : ℝ) :
    HasDerivAt (fun z ↦ talentiPrim R f (x,z)) (f (x,t)) t := by
  have hc : Continuous (fun z ↦ f (x,z)) := hf.comp (continuous_const.prodMk continuous_id)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (-R) t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem talentiLineIntegral_continuous (hR : 0 < R) (f : X × ℝ → ℝ) (hf : Continuous f) :
    Continuous (fun x ↦ ∫ t, f (x,t) ∂talentiLineMeasure R) := by
  simp_rw [talentiLineIntegral_eq_interval hR]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x t ↦ f (x,t)) (μ := volume) hf (-R) R

theorem talentiLineIntegral_pos (hR : 0 < R) (f : X × ℝ → ℝ) (hf : Continuous f)
    (hf' : ∀ p, 0 < f p) (x : X) :
    0 < ∫ t, f (x,t) ∂talentiLineMeasure R := by
  have h : StrictMono (fun t ↦ talentiPrim R f (x,t)) :=
    strictMono_of_deriv_pos fun t ↦ by
      rw [(talentiPrim_deriv R f hf x t).deriv]
      exact hf' _
  have h' := h (show -R < R from neg_lt_self hR)
  rw [talentiLineIntegral_eq_interval hR]
  simpa only [talentiPrim,intervalIntegral.integral_same] using h'

private def talentiCDF (R : ℝ) (f : X × ℝ → ℝ) (p : X × ℝ) : ℝ :=
  talentiPrim R f p / ∫ t, f (p.1,t) ∂talentiLineMeasure R

private theorem talentiCDF_continuous (hR : 0 < R) (f : X × ℝ → ℝ) (hf : Continuous f)
    (hf' : ∀ p, 0 < f p) :
    Continuous (talentiCDF R f) :=
  (talentiPrim_continuous R f hf).div ((talentiLineIntegral_continuous hR f hf).comp continuous_fst)
    (fun p ↦ (talentiLineIntegral_pos hR f hf hf' p.1).ne')

omit [TopologicalSpace X] in
private theorem talentiCDF_left (R : ℝ) (f : X × ℝ → ℝ) (x : X) :
    talentiCDF R f (x,-R) = 0 := by
  simp [talentiCDF,talentiPrim]

private theorem talentiCDF_right (hR : 0 < R) (f : X × ℝ → ℝ) (hf : Continuous f)
    (hf' : ∀ p, 0 < f p) (x : X) :
    talentiCDF R f (x,R) = 1 := by
  have h := (talentiLineIntegral_pos hR f hf hf' x).ne'
  rw [talentiLineIntegral_eq_interval hR] at h
  simp only [talentiCDF,talentiPrim,talentiLineIntegral_eq_interval hR,div_self h]

private theorem talentiCDF_deriv (R : ℝ) (f : X × ℝ → ℝ) (hf : Continuous f) (x : X) (t : ℝ) :
    HasDerivAt (fun z ↦ talentiCDF R f (x,z))
      (f (x,t) / ∫ z, f (x,z) ∂talentiLineMeasure R) t :=
  (talentiPrim_deriv R f hf x t).div_const (∫ z, f (x,z) ∂talentiLineMeasure R)

private theorem talentiCDF_strictMono (hR : 0 < R) (f : X × ℝ → ℝ) (hf : Continuous f)
    (hf' : ∀ p, 0 < f p) (x : X) :
    StrictMono (fun t ↦ talentiCDF R f (x,t)) :=
  strictMono_of_deriv_pos fun t ↦ by
    rw [(talentiCDF_deriv R f hf x t).deriv]
    exact div_pos (hf' _) (talentiLineIntegral_pos hR f hf hf' x)

private theorem exists_talentiQuantile (hS : 0 < S) (g : X × ℝ → ℝ) (hg : Continuous g)
    (hg' : ∀ p, 0 < g p) :
    ∃ Q : X × ℝ → ℝ, Continuous Q ∧ (∀ p, Q p ∈ talentiSeg S) ∧
      ∀ x t, t ∈ Icc (0:ℝ) 1 → talentiCDF S g (x,Q (x,t)) = t := by
  let G := talentiCDF S g
  let clip (p : X × ℝ) := max 0 (min 1 p.2)
  have hc : Continuous clip := continuous_const.max (continuous_const.min continuous_snd)
  have hG : Continuous G := talentiCDF_continuous hS g hg hg'
  have hex (p : X × ℝ) : ∃ t ∈ talentiSeg S, G (p.1,t) = clip p := by
    have hc' : Continuous (fun t ↦ G (p.1,t)) := hG.comp (continuous_const.prodMk continuous_id)
    apply intermediate_value_Icc (neg_le_self hS.le) hc'.continuousOn
    change clip p ∈ Icc (talentiCDF S g (p.1,-S)) (talentiCDF S g (p.1,S))
    rw [talentiCDF_left, talentiCDF_right hS g hg hg']
    exact ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  choose Q hQ he using hex
  refine ⟨Q,?_,hQ,?_⟩
  · rw [continuous_iff_continuousAt]
    intro p
    apply tendsto_order.mpr
    have hCa (a : ℝ) : Continuous (fun z : X × ℝ ↦ G (z.1,a)) :=
      hG.comp (continuous_fst.prodMk continuous_const)
    constructor
    · intro a ha
      have hlt : G (p.1,a) < clip p := (talentiCDF_strictMono hS g hg hg' p.1 ha).trans_eq (he p)
      filter_upwards [(hCa a).continuousAt.eventually_lt hc.continuousAt hlt] with z hz
      exact (talentiCDF_strictMono hS g hg hg' z.1).lt_iff_lt.mp (hz.trans_eq (he z).symm)
    · intro a ha
      have hlt : clip p < G (p.1,a) := (he p).symm.trans_lt (talentiCDF_strictMono hS g hg hg' p.1 ha)
      filter_upwards [hc.continuousAt.eventually_lt (hCa a).continuousAt hlt] with z hz
      exact (talentiCDF_strictMono hS g hg hg' z.1).lt_iff_lt.mp ((he z).trans_lt hz)
  · intro x t ht
    simpa only [clip,min_eq_right ht.2,max_eq_right ht.1] using he (x,t)

set_option maxHeartbeats 800000 in
private theorem talentiLine_transport (hR : 0 < R) (hS : 0 < S)
    (f g T : X × ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) (ht : Continuous T)
    (hf' : ∀ p, 0 < f p) (hg' : ∀ p, 0 < g p)
    (hl : ∀ x, T (x,-R) = -S) (hr : ∀ x, T (x,R) = S)
    (hd : ∀ x t, t ∈ Ioo (-R) R → HasDerivAt (fun z ↦ T (x,z))
      (f (x,t)/(∫ z, f (x,z) ∂talentiLineMeasure R) * (∫ z, g (x,z) ∂talentiLineMeasure S)/g (x,T (x,t))) t)
    (x : X) (H : ℝ → ℝ) (hH : Continuous H) :
    (∫ t, H (T (x,t))*f (x,t) ∂talentiLineMeasure R) =
      (∫ t, f (x,t) ∂talentiLineMeasure R)/(∫ t, g (x,t) ∂talentiLineMeasure S) *
      ∫ t, H t*g (x,t) ∂talentiLineMeasure S := by
  let A := ∫ t, f (x,t) ∂talentiLineMeasure R
  let B := ∫ t, g (x,t) ∂talentiLineMeasure S
  have ha : 0 < A := talentiLineIntegral_pos hR f hf hf' x
  have hb : 0 < B := talentiLineIntegral_pos hS g hg hg' x
  let F (t : ℝ) := H (T (x,t))*f (x,t)
  let G (p : X × ℝ) := H p.2 * g p
  let U (t : ℝ) := A/B * talentiPrim S G (x,T (x,t))
  have hT : Continuous (fun t ↦ T (x,t)) := ht.comp (continuous_const.prodMk continuous_id)
  have hc : Continuous F :=
    (hH.comp hT).mul (hf.comp (continuous_const.prodMk continuous_id))
  have hG : Continuous G := (hH.comp continuous_snd).mul hg
  have hu : Continuous U := continuous_const.mul
    ((talentiPrim_continuous S G hG).comp (continuous_const.prodMk hT))
  have du (t : ℝ) (ht' : t ∈ Ioo (-R) R) : HasDerivAt U (F t) t := by
    have d := ((talentiPrim_deriv S G hG x (T (x,t))).comp t (hd x t ht')).const_mul (A/B)
    have hne := (hg' (x,T (x,t))).ne'
    convert d using 1
    change H (T (x,t))*f (x,t) =
      A/B * (H (T (x,t))*g (x,T (x,t)) * (f (x,t)/A * B/g (x,T (x,t))))
    field_simp
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (neg_le_self hR.le)
    hu.continuousOn du (hc.intervalIntegrable _ _)
  change (∫ t, F t ∂talentiLineMeasure R) = A/B * ∫ t, H t*g (x,t) ∂talentiLineMeasure S
  rw [talentiLineIntegral_eq_interval hR,h,talentiLineIntegral_eq_interval hS]
  simp only [U,hr,hl,talentiPrim,G,intervalIntegral.integral_same,mul_zero,sub_zero]

set_option maxHeartbeats 800000 in
/-- The increasing coupling of two strictly positive continuous densities on
segments. Both the coupling and its coordinate derivative in the interior
are controlled by the original densities and their masses. -/
theorem exists_talentiLine (hR : 0 < R) (hS : 0 < S) (f g : X × ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g) (hf' : ∀ p, 0 < f p) (hg' : ∀ p, 0 < g p) :
    ∃ T : X × ℝ → ℝ, Continuous T ∧ (∀ p, T p ∈ talentiSeg S) ∧
      (∀ x, T (x,-R) = -S) ∧ (∀ x, T (x,R) = S) ∧
      (∀ x t, t ∈ Ioo (-R) R → HasDerivAt (fun z ↦ T (x,z))
        (f (x,t)/(∫ z, f (x,z) ∂talentiLineMeasure R) * (∫ z, g (x,z) ∂talentiLineMeasure S)/g (x,T (x,t))) t) ∧
      ∀ x (H : ℝ → ℝ), Continuous H →
        (∫ t, H (T (x,t))*f (x,t) ∂talentiLineMeasure R) =
          (∫ t, f (x,t) ∂talentiLineMeasure R)/(∫ t, g (x,t) ∂talentiLineMeasure S) *
          ∫ t, H t*g (x,t) ∂talentiLineMeasure S := by
  obtain ⟨Q,hQ,hQS,hInv⟩ := exists_talentiQuantile hS g hg hg'
  let T (p : X × ℝ) := Q (p.1,talentiCDF R f p)
  have ht : Continuous T :=
    hQ.comp (continuous_fst.prodMk (talentiCDF_continuous hR f hf hf'))
  have h0 (x : X) : T (x,-R) = -S := by
    apply (talentiCDF_strictMono hS g hg hg' x).injective
    simp only [T,talentiCDF_left,hInv x 0 (left_mem_Icc.mpr zero_le_one)]
  have h1 (x : X) : T (x,R) = S := by
    apply (talentiCDF_strictMono hS g hg hg' x).injective
    simp only [T,talentiCDF_right hR f hf hf',talentiCDF_right hS g hg hg',
      hInv x 1 (right_mem_Icc.mpr zero_le_one)]
  have hd (x : X) (t : ℝ) (ht' : t ∈ Ioo (-R) R) :
      HasDerivAt (fun z ↦ T (x,z))
        (f (x,t)/(∫ z, f (x,z) ∂talentiLineMeasure R) * (∫ z, g (x,z) ∂talentiLineMeasure S)/g (x,T (x,t))) t := by
    let y := talentiCDF R f (x,t)
    have hm := talentiCDF_strictMono hR f hf hf' x
    have hy : y ∈ Ioo (0:ℝ) 1 :=
      ⟨(talentiCDF_left R f x).symm.trans_lt (hm ht'.1),
        (hm ht'.2).trans_eq (talentiCDF_right hR f hf hf' x)⟩
    have hc : Continuous (fun z ↦ Q (x,z)) := hQ.comp (continuous_const.prodMk continuous_id)
    have hne := (div_pos (hg' (x,Q (x,y))) (talentiLineIntegral_pos hS g hg hg' x)).ne'
    have hrev : ∀ᶠ z in 𝓝 y, talentiCDF S g (x,Q (x,z)) = z := by
      filter_upwards [Icc_mem_nhds hy.1 hy.2] with z hz
      exact hInv x z hz
    have hq := HasDerivAt.of_local_left_inverse (hc.continuousAt (x := y))
      (talentiCDF_deriv S g hg x (Q (x,y))) hne hrev
    convert hq.comp t (talentiCDF_deriv R f hf x t) using 1
    dsimp only [T,y]
    rw [inv_div]
    ring
  exact ⟨T,ht,fun _ ↦ hQS _,h0,h1,hd,talentiLine_transport hR hS f g T hf hg ht hf' hg' h0 h1 hd⟩

end FixedMass

