import Critical.TangentThirdUniform
import Critical.TransitArcScalarVelocity
import Critical.TransitArcSourceRate

noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology Origin Match
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {s H K σ g b l N : ℝ} {w : E} {F : System Ω (Velocity E)}

theorem System.Initial.direction (hi : F.Initial μ s 0 0 g H K) (h : F.Good μ)
    (hk : 0 ≤ K) (hs : 0 < σ) (hb : |b| ≤ 1000*σ) (hl : |l| ≤ 800*σ)
    (hw : ‖w‖ ≤ 1) :
    Price s (3000*K*σ) (F.readings μ (0,b,2*g*l,σ • w)) := by
  obtain ⟨L,hL⟩ := h.linear
  have he : ((0,b,2*g*l,σ • w) : Velocity E) =
      b • ((0,1,0,0) : Velocity E) + (2*l) • ((0,0,g,0) : Velocity E) +
      σ • ((0,0,0,w) : Velocity E) := by
    simp [Prod.smul_mk,Prod.mk_add_mk]
    ring
  obtain ⟨_,h₁,h₂,h₃⟩ := hi
  rw [← funext hL] at h₁ h₂ h₃
  rw [← hL,he,map_add,map_add,map_smul,map_smul,map_smul]
  refine (((h₁.scale b).add (h₂.scale (2*l))).add ((h₃ w).scale σ)).weaken ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_pos hs]
  linarith only [mul_le_mul_of_nonneg_right hb hk,mul_le_mul_of_nonneg_right hl hk,
    mul_le_mul_of_nonneg_left hw (mul_nonneg hs.le hk),mul_nonneg hs.le hk]

theorem Feed.Wide.third_start (hn : Feed.Wide N)
    (hg : 0 < g) (hq : N*g^2 ≤ 64) (hs : 0 < σ) :
    3000*(N^(1/2000:ℝ)*g^3)*σ ≤ σ/Origin.root N^148 := by
  have hp := zero_lt_one.trans_le hn.1
  let R := Origin.root N
  have hr : 4000000000 ≤ R := hn.2.1
  have hr₀ : 0 < R := by linarith only [hr]
  have hb : N^(1/2000:ℝ) ≤ R :=
    Real.rpow_le_rpow_of_exponent_le hn.1 (by norm_num)
  have he : g ≤ 8/R^50 := by
    rw [le_div_iff₀ (by positivity)]
    apply (sq_le_sq₀ (by positivity) (by norm_num)).mp
    rw [mul_pow,← pow_mul,show (50:ℕ)*2 = 100 by decide,hundred hp]
    linarith only [hq]
  refine le_trans (b:=3000*(R*(8/R^50)^3)*σ) (by gcongr) ?_
  change _ ≤ σ/R^148
  rw [show 3000*(R*(8/R^50)^3)*σ = 1536000*σ/R^149 by field_simp;ring]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ σ*R^148),
    show 0 ≤ σ*R^148 by positivity]

end Critical.Tangent.Cubic
