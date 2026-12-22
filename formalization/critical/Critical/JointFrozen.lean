import Critical.JointAnchor
import Critical.JointGraph

/-! The anchor response j_r in Section 11 is the expectation with
the recorded matrix. It can be measured directly on the same samples
as the identity-matrix reading, without any change of measure. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 95000

namespace Readout.Schedule
variable {c : ℝ} (s : Schedule c) (j : ℕ)
  {G : KineticMatrix} (hG : matrixCube G (1/8))
  {Z : Type} [MeasurableSpace Z] (b : Sample Z)

theorem frozen_inverse {δ : ℝ} (hd : 0 < δ)
    (hh : ∀ z, Screen.Lower (matrixHeat G hG) (Screen.form (b.A z)) ((s.d j)^2) δ) :
    let T := fun z => resolved (s.frozen j hG (b.A z))
    Measurable T ∧ ∀ z, IsDomainInverse (s.frozen j hG (b.A z)) (T z) ∧
      ‖T z‖ ≤ (s.d j)^2/δ := by
  intro T
  let V := Screen.corr (matrixHeat G hG) ((s.d j)^2)
  have ht := sq_pos_of_pos (s.hd j)
  have h (z : Z) : IsDomainInverse (s.frozen j hG (b.A z)) (T z) ∧
      ‖T z‖ ≤ (s.d j)^2/δ := by
    have hc (u : UnitTorusDomain) : ‖(u:UnitTorusL2)‖^2 ≤
        (s.d j)^2/δ*(⟪b.A z u + V u,(u:UnitTorusL2)⟫_ℂ).re := by
      have he := hh z u
      rw [div_mul_eq_mul_div,div_le_iff₀ ht] at he
      rw [inner_add_left,Complex.add_re,div_mul_eq_mul_div,le_div_iff₀ hd,mul_comm _ δ,
        mul_comm ((s.d j)^2)]
      exact he
    obtain ⟨R,hr,hb⟩ := b.solve z V (div_pos ht hd) hc
    have he : ∃ T, IsDomainInverse (s.frozen j hG (b.A z)) T := ⟨R,hr⟩
    change IsDomainInverse (s.frozen j hG (b.A z)) (resolved (s.frozen j hG (b.A z))) ∧
      ‖resolved (s.frozen j hG (b.A z))‖ ≤ _
    rw [resolved,dif_pos he,he.choose_spec.unique hr]
    exact ⟨hr,hb⟩
  exact ⟨b.inverse_measurable V (R := T) (fun z => (h z).1),h⟩

end Readout.Schedule

namespace Trajectory.Chart
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
  (mesh : q.RadialChoice d B s)
  {N : ℝ} (p : Record.Point N q.L) (j : ℕ)
  (hr : Nonempty (Seed.Mesh s.setup (scale j) (Seed.micro (q.L+1) B p.i)))
  (hn : 0 < (⌊p.i.length⌋₊:ℝ))

def anchor (c : ℝ) :=
  let a := q.lineSample φ W d B s m mesh p j hr hn c
  let hg := matrixCube_of_upper p.symm p.cube
  (d.s.data j).K⁻¹^2 * (∫ z, ‖resolved (d.s.frozen j hg (a.A z)) zeroMode‖^2 ∂supply P)

theorem line_anchor (h : Response (q.lineOperator φ W d B s m mesh p j hr hn))
    (hb : 0 < B) (fit : Fits s.setup (scale j) ⌊p.i.length⌋₊ m.width.B)
    (hp : Seed.Principal p.kinetic) (good : s.setup.Good (scale j) ⌊p.i.length⌋₊)
    (near : matrixCube p.G ((10*s.setup.δ)/256))
    {ε : ℝ} (he : 0 ≤ ε) (hg : matrixCube p.G ε) (c : ℝ) :
    |(d.s.data j).K⁻¹^2 * (∫ z, ‖h.u c z‖^2 ∂supply P) -
      q.anchor φ W d B s m mesh p j hr hn c| ≤ 512*ε/(5*s.δ)^3 := by
  let r := mesh j p.i hr
  let a := Readout.reference p
  let b := base p.i B (q.massExtension p.i c) p.kinetic r.k
  let f := (m.replay r a r.k ⌊p.i.length⌋₊).flow r hn b
  let A := q.lineSample φ W d B s m mesh p j hr hn c
  have hG := matrixCube_of_upper p.symm p.cube
  have hl := add_nonneg q.hL zero_le_one
  have hc := q.massExtension_bound p.i c
  have hh (ω : Space Ω) : Screen.Lower (matrixHeat p.G hG) (Screen.form (A.A ω))
      ((d.s.d j)^2) (10*s.δ) := by
    let z := m.data W φ p.i r r.k ω
    let hrun := f.run b z hp (base_clipped p.i B (q.massExtension p.i c) p.kinetic
      r.k hl hb hc z) good (m.replay_geometry p.i r B (q.massExtension p.i c)
        p.kinetic hn r.k hG fit rfl z)
    have he : (f.layer b r.k).start.A z = A.A ω :=
      m.same_start W φ p.i r B (q.massExtension p.i c) p.kinetic a hn r.k r.k le_rfl ω
    have ht : hrun.t r.k = (d.s.d j)^2 := (f.time b r.k).trans (r.read_time d.s j)
    rw [← he]
    exact hrun.evolution.at_radius (le_refl r.k) ht.le (by
      rw [ht]
      exact le_mul_of_one_le_left (sq_nonneg _)
        (le_add_of_nonneg_right (half_pos hrun.positive).le))
  have hd := mul_pos (show (0:ℝ) < 10 by norm_num) s.pos
  obtain ⟨R,_,hi⟩ := d.s.physical_resolvent j A hd (m.rawGap W φ d.s j p.i r
    (q.massExtension p.i c) p.kinetic hn hG hl hb hc fit rfl hp good near)
  obtain ⟨hm,ht⟩ := d.s.frozen_inverse j hG A hd hh
  refine d.s.frozen_change (supply P) j hG he hg (mul_pos (by norm_num) s.pos)
    (h.measurable c) hm (h.inverse c) (fun z => (ht z).1) ?_ ?_
  · intro z
    rw [(h.inverse c z).unique (hi z).1,show 5*s.δ = 10*s.δ/2 by ring]
    exact (hi z).2
  · intro z
    exact (ht z).2.trans (div_le_div_of_nonneg_left (sq_nonneg _) (by have := s.pos; positivity)
      (by linarith only [s.pos]))

end Trajectory.Chart
end Critical
