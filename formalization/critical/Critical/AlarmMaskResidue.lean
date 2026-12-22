import Critical.AlarmMaskReserve

/-! Exact error identity for the pre-insertion inverse. A charge
at a fixed depth is multiplied by the ratio of the two times. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


namespace Track
variable {b : Visit (law P : Measure (Space Ω)) scope} {ω : Space Ω} (x : Track b ω)

theorem residue (hr : b.p.Origin W φ L B) (d j : ℕ)
    (f : EuclideanRealL2) (y : UnitTorusL2) :
    let u := x.u d f
    let s := (x.level (d+j)).s
    let p := x.medium (d+j)
    let w := s • Screen.corr b.p.a s u - y
    (u:UnitTorusL2) - p.step.R ((s⁻¹:ℝ) • y) =
      p.step.R ((x.level d).A u - (∑ i ∈ Finset.range j, x.cell d i f) +
        (s⁻¹:ℝ) • w) := by
  intro u s p w
  have hs : 0 < s := p.step.pos
  have he : (b.p.pre (b.j-(d+j))).A ω u =
      (x.level d).A u - (∑ i ∈ Finset.range j, x.cell d i f) := by
    rw [x.Hamiltonian,Sample.apply,Sample.apply,principal hr,principal hr]
    exact eq_sub_of_add_eq (by rw [add_assoc]; exact congrArg (_ + ·) (x.sum_cell d j f))
  have hi : p.step.R ((b.p.pre (b.j-(d+j))).A ω u + Screen.corr b.p.a s u) =
      (u:UnitTorusL2) := p.step.eqn.inverse_apply u
  unfold w
  rw [← he,smul_sub,inv_smul_smul₀ hs.ne',← add_sub_assoc,map_sub,hi]

theorem normalized_loss (hr : b.p.Origin W φ L B) (d j : ℕ)
    (f : EuclideanRealL2) (y : UnitTorusL2) :
    let u := x.u d f
    let s := (x.level (d+j)).s
    let p := x.medium (d+j)
    let D := 10*q.setup.δ
    ‖(u:UnitTorusL2) - p.step.R ((s⁻¹:ℝ) • y)‖ ≤ D⁻¹*(
      s/b.time*((1+D⁻¹)*‖f‖) + (∑ i ∈ Finset.range j, s*‖x.cell d i f‖) +
        ‖s • Screen.corr b.p.a s u - y‖) := by
  intro u s p D
  let w := s • Screen.corr b.p.a s u - y
  let E := (1+D⁻¹)*‖f‖
  have hs : 0 < s := p.step.pos
  have hd : 0 < D := mul_pos (by norm_num) q.setup.pos
  have hh : ‖(x.level d).A u‖ ≤ b.time⁻¹*E := by
    have ha := x.source_bound d f
    rw [show (b.site.window ω).L^2 = b.time⁻¹ by
      exact (inv_eq_iff_eq_inv.mp (b.site.window ω).inv_sq)] at ha
    exact ha
  have he := x.residue hr d j f y
  change (u:UnitTorusL2) - p.step.R ((s⁻¹:ℝ) • y) =
    p.step.R ((x.level d).A u - (∑ i ∈ Finset.range j, x.cell d i f) + (s⁻¹:ℝ) • w) at he
  rw [he,← Finset.mul_sum]
  refine (p.step.R.le_of_opNorm_le (p.R_norm hd) _).trans ?_
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans
      (add_le_add hh (norm_sum_le _ _))) le_rfl)) (div_pos hs hd).le).trans_eq ?_
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
  change s/D * (b.time⁻¹*E + (∑ i ∈ Finset.range j, ‖x.cell d i f‖) +
    s⁻¹*‖w‖) = D⁻¹ * (s/b.time*E+s*(∑ i ∈ Finset.range j, ‖x.cell d i f‖)+‖w‖)
  have ht : 0 < b.time := b.p.r.pos _
  field_simp
  ring

end Track
end Critical.Shield.Alarm
