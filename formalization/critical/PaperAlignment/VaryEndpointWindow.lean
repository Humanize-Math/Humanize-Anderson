import PaperAlignment.VaryEndpointCenter

/-! Any moving terminal sequence satisfying the determinant-normalized
window is eventually representable by genuine finite-cutoff frames. -/
noncomputable section
namespace Critical.VaryEndpoint
open Modes Filter Topology

structure Window {ι : Type*} (l : Filter ι) (u : ℝ)
    (i : ι → Cutoff) (G : ι → KineticMatrix) : Prop where
  cutoff : Tendsto (fun n => (i n).ε) l (𝓝 0)
  symmetric : ∀ᶠ n in l, ∀ a b, G n a b = G n b a
  size : ∃ C : ℝ, ∀ᶠ n in l, matrixCube (G n) (C / (i n).length)
  reciprocal : Tendsto (fun n => error u (i n) (G n)) l (𝓝 0)

def normalize (i : Cutoff) (G : KineticMatrix) : Cutoff :=
  if h : 0 < Real.sqrt G.det then
    { i with strength := i.strength / Real.sqrt (Real.sqrt G.det)
             coupling_pos := div_pos i.coupling_pos (Real.sqrt_pos.mpr h) }
  else i

theorem normalize_ε (i : Cutoff) (G : KineticMatrix) : (normalize i G).ε = i.ε := by
  unfold normalize
  split <;> rfl

theorem normalize_length (i : Cutoff) (G : KineticMatrix) :
    (normalize i G).length = i.length := by rw [Cutoff.length,normalize_ε]; rfl

theorem normalize_y (i : Cutoff) {G : KineticMatrix} (h : 0 < Real.sqrt G.det) :
    (normalize i G).y = clock i G := by
  rw [Cutoff.y,normalize_length,normalize,dif_pos h]
  change 2 * Real.pi ^ 2 * i.length / (i.strength / Real.sqrt (Real.sqrt G.det))^2 = _
  rw [div_pow, Real.sq_sqrt h.le,clock,Cutoff.y,div_div_eq_mul_div]
  ring

namespace Window
variable {ι : Type*} {l : Filter ι} {i : ι → Cutoff} {u : ℝ}
  {G : ι → KineticMatrix} (h : Window l u i G)
include h

theorem length : Tendsto (fun n => (i n).length) l atTop := by
  have he : Tendsto (fun n => (i n).ε) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h.cutoff, .of_forall fun n => (i n).positive⟩
  change Tendsto (fun n => Real.log (1 / (i n).ε)) l atTop
  simpa only [one_div, Function.comp_def] using
    Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp he)

theorem small {δ : ℝ} (hd : 0 < δ) : ∀ᶠ n in l, matrixCube (G n) δ := by
  obtain ⟨C,hC⟩ := h.size
  filter_upwards [hC,((tendsto_const_nhds (x := C)).div_atTop h.length).eventually
    (ge_mem_nhds hd)] with n hn hh a b
  exact (hn a b).trans hh

theorem det : Tendsto (fun n => Real.sqrt (G n).det) l (𝓝 1) := by
  obtain ⟨C,hC⟩ := h.size
  have ht := (tendsto_const_nhds (x := C)).div_atTop h.length
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hs := ht.const_mul 9
  rw [mul_zero] at hs
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hs
  filter_upwards [hC,ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/32))] with n hn hh
  rw [Real.norm_eq_abs]
  exact TwoLoop.Return.det_control ((abs_nonneg _).trans (hn 0 0)) hh hn

theorem normalized :
    Tendsto (fun n => normalize (i n) (G n)) l (Cutoff.approach u) := by
  refine Cutoff.tendsto_iff.mpr ⟨by simpa only [normalize_ε] using h.cutoff,
    h.reciprocal.congr' ?_⟩
  filter_upwards [h.det.eventually (lt_mem_nhds zero_lt_one)] with n hn
  rw [Cutoff.error,normalize_y _ hn,normalize_length]
  rfl

theorem ratio : Tendsto (fun n => (i n).y/(i n).length) l (𝓝 1) := by
  have ht := (ratio_limit h.normalized).div h.det one_ne_zero
  rw [div_one] at ht
  refine ht.congr' ?_
  filter_upwards [h.det.eventually (lt_mem_nhds zero_lt_one)] with n hn
  rw [Pi.div_apply,normalize_y _ hn,normalize_length,clock]
  have hp : (0:ℝ) < Real.sqrt (G n).det := hn
  have hL := (i n).length_pos
  field_simp
  ring

theorem band : ∀ᶠ n in l, Record.Corridor (i n).length (i n) := by
  filter_upwards [h.ratio.eventually (le_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    h.ratio.eventually (ge_mem_nhds (by norm_num : (1:ℝ) < 2))] with n ha hb
  refine ⟨rfl,?_,(div_le_iff₀ (i n).length_pos).mp hb⟩
  linarith only [(le_div_iff₀ (i n).length_pos).mp ha]

theorem frames : ∀ᶠ n in l, ∃ p : Frame, p.i = i n ∧ p.G = G n := by
  filter_upwards [h.band,h.small (by norm_num : (0:ℝ)<1/8),h.symmetric] with n hn hb hs
  exact ⟨⟨i n,G n,hs,hb,hn⟩,rfl,rfl⟩

omit h in
theorem perturbation (hi : Tendsto i l (Cutoff.approach u))
    {J : KineticMatrix} (hs : ∀ a b, J a b = J b a) :
    Window l (u + J.trace/2) i (fun n => perturb J (i n).length) := by
  obtain ⟨C,_,hb⟩ := perturb_control J
  refine ⟨(Cutoff.tendsto_iff.mp hi).1,.of_forall ?_,⟨C,.of_forall
    fun n => hb (i n).length_pos⟩,perturb_window hi J⟩
  intro n a b
  simp only [perturb, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,hs a b,eq_comm]

end Window
end Critical.VaryEndpoint
