import Critical.FastReading
import Critical.StripRay

noncomputable section
namespace Critical.LinearFlow.Meter
open Set Filter Coordinates Topology Trajectory
open scoped NNReal
set_option maxHeartbeats 260000

variable {N C D E ε : ℝ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : Y → Fast} {x v : Y}

def scaleReading (N : ℝ) (u : Fast) := N • coordinates u

theorem Control.reading_dist (h : Control D C) (hn : 0 < N)
    {u z : Fast} (hu : u ∈ box D) (hz : z ∈ box D) :
    dist (scaleReading N u) (scaleReading N z) ≤ N*C*dist u z := by
  rw [scaleReading,scaleReading,dist_eq_norm,← smul_sub,norm_smul,
    Real.norm_eq_abs,abs_of_pos hn,mul_assoc,dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (h.change hu hz) hn.le

omit [NormedSpace ℝ Y] in
theorem Control.reading_near (h : Control D C) (hn : 0 < N)
    (hf : NearLip F x) (hi : F x ∈ interior (box D)) :
    NearLip (fun z => scaleReading N (F z)) x := by
  have hc := zero_lt_one.trans_le h.large
  have hb : ∀ᶠ z in 𝓝 x, F z ∈ box D := hf.continuousAt.eventually (mem_interior_iff_mem_nhds.mp hi)
  obtain ⟨K,hK,S,hS,hf⟩ := hf
  refine ⟨N*C*K,by positivity,S ∩ F ⁻¹' box D,inter_mem hS hb,?_⟩
  rintro y ⟨hy,hy'⟩ z ⟨hz,hz'⟩
  exact (h.reading_dist hn hy' hz').trans
    ((mul_le_mul_of_nonneg_left (hf y hy z hz) (by positivity : 0 ≤ N*C)).trans_eq (mul_assoc _ _ _).symm)

theorem Control.reading_ray (h : Control D C) (hn : 0 < N)
    (hf : NearLip F x) (hi : F x ∈ interior (box D))
    (hr : Ray F x v ε) (he : N*C*ε ≤ E) :
    Ray (fun z => scaleReading N (F z)) x v E := by
  have hc := zero_lt_one.trans_le h.large
  have hn' := mul_pos hn hc
  intro r hE
  have hh : Tendsto (fun u : ℝ => x+u • v) (𝓝[>] 0) (𝓝 x) := by
    have h₀ : Continuous (fun u : ℝ => x + u • v) := by fun_prop
    simpa using (h₀.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have hb : ∀ᶠ u in 𝓝[>] (0:ℝ), F (x + u • v) ∈ box D :=
    (hf.continuousAt.tendsto.comp hh).eventually (mem_interior_iff_mem_nhds.mp hi)
  have he' : ε < r/(N*C) := (lt_div_iff₀ hn').mpr ((mul_comm _ _).trans_lt (he.trans_lt hE))
  filter_upwards [hb,hr _ he'] with u hu h₁
  refine (h.reading_dist hn hu (interior_subset hi)).trans
    ((mul_le_mul_of_nonneg_left h₁ hn'.le).trans_eq ?_)
  rw [← mul_assoc,mul_div_cancel₀ _ hn'.ne']

end Critical.LinearFlow.Meter
