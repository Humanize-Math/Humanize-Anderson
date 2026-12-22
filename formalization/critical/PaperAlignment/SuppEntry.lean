import PaperAlignment.SuppPrice

/-! A single earlier boundary is charged at its own point norm. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance suppEntryInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 380000
set_option synthInstance.maxHeartbeats 90000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β N K B L J : ℝ} {q : Plan β} {m : Method q.setup}
open Alarm.OffBall Vary MeanPath Spatial SmallBall
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Tangent.Even
variable {κ n H c ρ : ℝ} {D p v o : ℕ}


open Set


open scoped ENNReal

def pastSize {α : Type} [MeasurableSpace α] (μ : Measure α) (p : ℕ) (n H : ℝ) (X : α → ℂ) :=
  max (Real.exp (-n)*H) (eLpNorm X p μ).toReal

theorem single_entry {X Y : (ℕ → Ω) → ℂ} {S : Set (ℕ → Ω)} {x : UnitTorus}
    (hs : MeasurableSet S) (hp : p ≠ 0) (hn : 4 ≤ n) (hh : 0 < H)
    (hy : Measurable[(rawInfo W (Metric.closedBall x ρ)).space] Y)
    (hb : Bound ((ν₀).restrict S) (2*p) X (Real.exp (c*n)*H))
    (he : Bound ((ν₀).restrict S) p (fun z => X z - Y z) (Real.exp (-2*n)*H))
    (hf : (ν₀).real Sᶜ ≤ Real.exp (-(2*(c+1)+2)*n)^p)
    (hε : 2*Real.exp (-n) ≤ (n^(v+o+1))⁻¹) :
    LocalPieces W p 1 v o n ρ (2*(c+1)+1) (pastSize ((ν₀).restrict S) p n H X)
      (S.indicator X) := by
  let G := pastSize ((ν₀).restrict S) p n H X
  have hG : Real.exp (-n)*H ≤ G := le_max_left _ _
  have hg : 0 < G := (mul_pos (Real.exp_pos _) hh).trans_le hG
  have hx : Bound ((ν₀).restrict S) p X (n^0*G) := by
    refine ⟨by positivity,hb.measured,?_⟩
    rw [pow_zero,one_mul]
    have hu := ((hb.indicator hs).limit (show p ≤ 2*p by omega)).mem.eLpNorm_lt_top
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hs] at hu
    exact (ENNReal.le_ofReal_iff_toReal_le hu.ne hg.le).mpr (le_max_right _ _)
  have hc : Real.exp (c*n)*H ≤ Real.exp ((c+1)*n)*G := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hG (Real.exp_pos _).le)
    rw [←mul_assoc,←Real.exp_add]
    ring_nf
    exact le_rfl
  have hl : Real.exp (-2*n)*H ≤ Real.exp (-n)*G := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hG (Real.exp_pos _).le)
    rw [←mul_assoc,←Real.exp_add]
    ring_nf
    exact le_rfl
  obtain ⟨Λ,u,π,Z,R,hZ,hz,hw,h₁,h₂,hr,hd⟩ :=
    single_price hs hp hn hg hy hx (hb.mono hc) (he.mono hl) hf
  refine ⟨Λ,u,π,Z,R,hZ,hz,hw,h₁,h₂,hr.mono ?_,hd⟩
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right hε hg.le

theorem single_error (v o : ℕ) :
    ∀ᶠ n : ℝ in atTop, 2*Real.exp (-n) ≤ (n^(v+o+1))⁻¹ := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(v+o+1:ℕ):ℝ) 1 zero_lt_one
  filter_upwards [h.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    eventually_gt_atTop (0:ℝ)] with n hh hn
  rw [Real.rpow_natCast,neg_one_mul] at hh
  rw [←one_div,le_div_iff₀ (by positivity)]
  linarith only [hh]

end Critical.Shield.Method
