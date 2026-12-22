import Critical.FastMix

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Coordinates Topology Trajectory.Body Trajectory.Body.Link
set_option maxHeartbeats 400000

variable {N W D C J δ K ε r b v : ℝ} {a L : Kinetic} {x y u w : Fast} {p : Path}

/-- Leading coefficient at a symmetric anchor with its actual ten
independent coordinates. -/
def leading (a : Kinetic) : ℝ := (2*Real.pi^2*root a)⁻¹
def leadingMark (a L : Kinetic) : ℝ := fderiv ℝ leading a L

theorem leading_positive (h : ‖a‖ ≤ radius) : 0 < leading a := by
  have hp := radius_exists.choose_spec.2 a h
  unfold leading
  positivity

theorem leading_smooth (h : ‖a‖ ≤ radius) : DifferentiableAt ℝ leading a := by
  have he (i j : Fin 4) : ContDiffAt ℝ 1 (fun z : Kinetic => G (0,0,z) i j) a := by
    simp only [G,Matrix.of_apply]
    exact contDiffAt_const.add
      ((ContinuousLinearMap.proj (index i j) : Kinetic →L[ℝ] ℝ).contDiff.contDiffAt)
  have hc : ContDiffAt ℝ 1 (fun z : Kinetic => (G (0,0,z)).det) a := by
    simp_rw [Matrix.det_apply',Fin.prod_univ_four]
    apply ContDiffAt.sum
    intro i _
    exact contDiffAt_const.mul ((((he _ _).mul (he _ _)).mul (he _ _)).mul (he _ _))
  have hh := radius_exists.choose_spec.2 a h
  have hm : 0 < (G (0,0,a)).det := Real.sqrt_pos.mp hh
  have hd : DifferentiableAt ℝ root a := (hc.sqrt hm.ne').differentiableAt le_rfl
  exact (hd.const_mul _).inv (by positivity : 2*Real.pi^2*root a ≠ 0)

private theorem test_line (a : Kinetic) (x : ℝ) :
    (coordinates (x,a)).1 = (leading a*x)⁻¹ := by
  simp only [coordinates,leading,div_eq_mul_inv,mul_inv,inv_inv]

/-- Differentiate the reciprocal coupling before comparing with the
measured displacement of the determinant. -/
theorem ideal_response (hd : 0 < D) (hn : 0 < N) (hb : 0 < b)
    (hx : (N*b,a) ∈ box D) (v : ℝ) (L : Kinetic) :
    N • tangent (N*b,a) (N*v,L) =
      (variation (leading a) (leadingMark a L) b v,N • L) := by
  have h := Metric.mem_closedBall.mp hx.2
  rw [dist_zero_right] at h
  let f (s : ℝ) := N*b+s*(N*v)
  let g (s : ℝ) := a+s • L
  have hf : HasDerivAt f (N*v) 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const (N*v)).const_add (N*b))
  have hg : HasDerivAt g L 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const L).const_add a)
  have hf₀ : f 0 = N*b := by simp [f]
  have hg₀ : g 0 = a := by simp [g]
  have hd' : HasDerivAt (fun s => leading (g s)) (leadingMark a L) 0 := by
    have hg' : DifferentiableAt ℝ leading (g 0) := hg₀.symm ▸ leading_smooth h
    simpa only [hg₀,Function.comp_def,leadingMark] using hg'.hasFDerivAt.comp_hasDerivAt 0 hg
  have hp : 0 < leading a := leading_positive h
  have hi := (hd'.mul hf).inv (by rw [hf₀,hg₀]; positivity)
  have he : DifferentiableAt ℝ coordinates (f 0,g 0) := by
    rw [hf₀,hg₀]
    exact (smooth hd hx).differentiableAt (by norm_num)
  have hr := he.hasFDerivAt.comp_hasDerivAt 0 (hf.prodMk hg)
  have hl := hi.prodMk hg
  have hm : (fun s => coordinates (f s,g s)) =
      (fun s => ((leading (g s)*f s)⁻¹,g s)) := by
    funext s
    exact Prod.ext (test_line _ _) rfl
  change HasDerivAt (fun s => coordinates (f s,g s))
    (tangent (f 0,g 0) (N*v,L)) 0 at hr
  rw [hm,hf₀,hg₀] at hr
  rw [hr.unique hl,hf₀,hg₀]
  refine Prod.ext ?_ rfl
  simp only [Prod.smul_fst,smul_eq_mul,variation]
  field_simp
  ring

end Critical.LinearFlow.Meter

