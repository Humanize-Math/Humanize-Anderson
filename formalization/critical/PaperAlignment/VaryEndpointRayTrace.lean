import PaperAlignment.VaryEndpointScore
import PaperAlignment.VaryEndpointDilation

/-! Recentering when the detector is not homogeneous. The exact ray
reduction uses amplitude a⁻¹. We prove that the two half-height centers
differ by o(L⁻¹ᐟ⁴) after rescaling, rather than identifying them exactly. -/
noncomputable section
namespace Critical.VaryEndpoint
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

structure Ray (p : ℕ → Frame) (u : ℝ) : Prop where
  window : Window atTop u (fun n => (p n).i) (fun n => (p n).G)
  scalar : ∀ᶠ n in atTop, ∃ a : ℝ, (p n).G = a • (1:KineticMatrix)

namespace Frame

def factor (p : Frame) : ℝ := p.G 0 0
def flat (p : Frame) : Cutoff := normalize p.i p.G

theorem factor_pos (p : Frame) : 0 < p.factor := by
  have hh := (abs_le.mp (p.cube 0 0)).1
  rw [Matrix.one_apply_eq] at hh
  unfold factor
  linarith

theorem flat_width (p : Frame) : p.flat.width = p.i.width := by
  rw [flat,Cutoff.width,normalize_length,Cutoff.width]

end Frame

namespace Ray
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {u : ℝ} {ν : ℝ → Law} {p : ℕ → Frame} {c : ℕ → ℝ} {m : ℝ}
  (r : Ray p u)
include r

theorem factor : Tendsto (fun n => (p n).factor) atTop (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [r.window.small (half_pos hε)] with n hn
  specialize hn 0 0
  rw [Matrix.one_apply_eq] at hn
  rw [Real.dist_eq]
  exact hn.trans_lt (half_lt_self hε)

theorem inv_factor : Tendsto (fun n => (p n).factor⁻¹) atTop (𝓝 1) := by
  simpa only [inv_one] using r.factor.inv₀ one_ne_zero

theorem law (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) :
    ∀ᶠ n in atTop, ∀ b : ℝ, (p n).law φ W b = dilate (p n).factor⁻¹
      (physicalLaw φ W (p n).flat (b/(p n).factor)) := by
  filter_upwards [r.scalar] with n hn
  obtain ⟨a,ha⟩ := hn
  have he : (p n).factor = a := by
    rw [Frame.factor,ha,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
  exact (p n).law_ray φ W (he.symm ▸ ha) (p n).factor_pos

theorem flat : Tendsto (fun n => (p n).flat) atTop (Cutoff.approach u) := r.window.normalized

theorem moving_raw (h : KernelFamily φ W u ν)
    (hc : Tendsto (fun n => (c n/(p n).factor - referenceMass φ W (p n).flat) /
      (p n).flat.width) atTop (𝓝 m)) :
    Tendsto (fun n => (p n).law φ W (c n)) atTop (𝓝 (ν m)) := by
  apply (tendsto_dilate (family_moving h r.flat (c := fun n => c n/(p n).factor) hc)
    r.inv_factor).congr'
  filter_upwards [r.law φ W] with n hn
  exact (hn _).symm

theorem escape_raw (h : KernelFamily φ W u ν)
    (hc : Tendsto (fun n => |(c n/(p n).factor - referenceMass φ W (p n).flat) /
      (p n).flat.width|) atTop atTop) :
    Tendsto (fun n => score ((p n).law φ W (c n))) atTop (𝓝 0) := by
  have he := (family_escape h r.flat (c := fun n => c n/(p n).factor) hc).const_mul 2
  rw [mul_zero] at he
  refine squeeze_zero' (.of_forall fun n => ((p n).positive φ W _).le) ?_ he
  filter_upwards [r.law φ W,r.inv_factor.abs.eventually
    (ge_mem_nhds (by norm_num : |(1:ℝ)| < 2))] with n hn hb
  rw [hn]
  exact score_dilate hb _

theorem center (h : KernelFamily φ W u ν) :
    Tendsto (fun n => ((p n).referenceMass φ W - (p n).factor * referenceMass φ W (p n).flat) /
      ((p n).factor * (p n).flat.width)) atTop (𝓝 0) := by
  let b := fun n => (p n).factor * referenceMass φ W (p n).flat
  let s := fun n => (p n).factor * (p n).flat.width
  let d := fun n y => b n + s n*y
  let Q := fun n y => score ((p n).law φ W (d n y))
  have hs (n) : 0 < s n := mul_pos (p n).factor_pos (p n).flat.width_pos
  have hid (n) (x : ℝ) :
      (d n x / (p n).factor - referenceMass φ W (p n).flat) / (p n).flat.width = x := by
    unfold d b s
    have ha := (p n).factor_pos
    have hw := (p n).flat.width_pos
    field_simp
  have hp (n) : Profile (Q n) := ((p n).profile φ W).affine (b n) (hs n)
  have he (n) : Critical.center (Q n) = ((p n).referenceMass φ W - b n) / s n :=
    center_affine ((p n).profile φ W) (b n) (hs n)
  have hh := (tendsto_center_moving (P := score ∘ ν) hp (family_positive h)
    (fun z x hz => (score_cont.tendsto _).comp
      (r.moving_raw h (c := fun n => d n (z n)) (by simp_rw [hid]; exact hz)))
    (fun z hz => r.escape_raw h (c := fun n => d n (z n)) (by simp_rw [hid]; exact hz))).2
  simp_rw [he,(family_profile h).2] at hh
  exact hh

end Ray
end Critical.VaryEndpoint
