import Critical.NodeBounds
import Critical.GapRandom
import Critical.GapComparison
import Critical.TensorSolve

/-!
# Anisotropic endpoints of the damped readout

The two physical operators need only be measurable elliptic samples.
Their lower forms come from one path of positive insertions. The
auxiliary lines use the original anisotropic reference at radius r.
The last line uses the identity measurement at the cap d. Only the
bounded spectral corrections change in passing between these forms.
-/
noncomputable section
namespace Critical.Readout
open PAM4D FixedMass MeasureTheory Modes
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1200000

variable {c : ℝ} {s : Schedule c} {r : Rates s.budget} {i : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {d f : Sample Ω}

/-- A pointwise comparison may use an arbitrary finite schedule of
intermediate operators. Its two endpoint forms, including the mass
and the actual realization of the noise, are fixed. -/
structure TensorPath (s : Schedule c) (i : ℕ) (a : RealAxis.HeatSymbol) (δ : ℝ)
    (A B : Hamiltonian) where
  F : ℕ → Screen.Form
  t : ℕ → ℝ
  last : ℕ
  k : ℕ
  evo : Screen.Evolution a F t δ last
  left : F k = Screen.form A
  right : F last = Screen.form B
  le : k ≤ last
  observe : t k ≤ (s.r i)^2 ∧ (s.r i)^2 ≤ (1+δ/2)*t k
  cap : t last ≤ (s.d i)^2 ∧ (s.d i)^2 ≤ (1+δ/2)*t last

namespace TensorPath
variable {a : RealAxis.HeatSymbol} {δ : ℝ} {A B : Hamiltonian}
    (p : TensorPath s i a δ A B)

private theorem scale_gap {t z w : ℝ} (ht : 0 < t)
    (h : δ/t*z ≤ w) : δ*z ≤ t*w := by
  rw [div_mul_eq_mul_div,div_le_iff₀ ht] at h
  exact h.trans_eq (mul_comm _ _)

include p

theorem initial (u : UnitTorusDomain) :
    δ*‖(u:UnitTorusL2)‖^2 ≤
      (s.r i)^2*(⟪a.screened (-Real.log (s.r i)) A u,(u:UnitTorusL2)⟫_ℂ).re := by
  have hh := p.evo.at_radius p.le p.observe.1 p.observe.2 u
  rw [p.left,Screen.level,Screen.corr_radius a (s.hr i)] at hh
  rw [RealAxis.HeatSymbol.screened_apply,inner_add_left,Complex.add_re]
  exact scale_gap (sq_pos_of_pos (s.hr i)) hh

theorem increase (u : UnitTorusDomain) :
    (⟪A u,(u:UnitTorusL2)⟫_ℂ).re ≤ (⟪B u,(u:UnitTorusL2)⟫_ℂ).re := by
  have hh := p.evo.increase p.le le_rfl u
  rw [p.left,p.right] at hh
  exact hh

theorem terminal (hn : Screen.Near a δ) : s.TerminalGap i B δ := by
  intro u
  have ht := sq_pos_of_pos (s.hd i)
  have hh := p.evo.at_radius le_rfl p.cap.1 p.cap.2 u
  rw [p.right] at hh
  have h := hn.half p.evo.hd (by linarith only [p.evo.small]) ht (u:UnitTorusL2)
    (q := Screen.form B u) hh
  rw [inner_add_left,Complex.add_re]
  exact scale_gap ht h

end TensorPath

structure TensorEndpoints (r : Rates s.budget) (i : ℕ) (d f : Sample Ω) where
  δ : ℝ
  positive : 0 < δ
  allowance : 2/δ*(1+gapCost δ) ≤ r.B
  symbol : RealAxis.HeatSymbol
  initial : ∀ ω (u : UnitTorusDomain), δ*‖(u:UnitTorusL2)‖^2 ≤
    (s.r i)^2*(⟪symbol.screened (-Real.log (s.r i)) (d.A ω) u,(u:UnitTorusL2)⟫_ℂ).re
  increase : ∀ ω (u : UnitTorusDomain),
    (⟪d.A ω u,(u:UnitTorusL2)⟫_ℂ).re ≤ (⟪f.A ω u,(u:UnitTorusL2)⟫_ℂ).re
  terminal : ∀ ω, s.TerminalGap i (f.A ω) δ

namespace TensorEndpoints

def of_evolution (d f : Sample Ω) {a : RealAxis.HeatSymbol} {δ : ℝ}
    (hd : 0 < δ) (hB : 2/δ*(1+gapCost δ) ≤ r.B) (hn : Screen.Near a δ)
    (h : ∀ ω, Nonempty (TensorPath s i a δ (d.A ω) (f.A ω))) :
    TensorEndpoints r i d f where
  δ := δ
  positive := hd
  allowance := hB
  symbol := a
  initial ω := (h ω).some.initial
  increase ω := (h ω).some.increase
  terminal ω := (h ω).some.terminal hn

private theorem real_form (d : Sample Ω) (ω : Ω) (u : UnitTorusDomain) :
    (⟪d.A ω u,(u:UnitTorusL2)⟫_ℂ).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [inner_conj_symm,d.symmetric]

private theorem solve_gap (d : Sample Ω) (ω : Ω) (V : Operator)
    {t δ : ℝ} (ht : 0 < t) (hd : 0 < δ)
    (hg : ∀ u : UnitTorusDomain, δ*‖(u:UnitTorusL2)‖^2 ≤
      t^2*(⟪d.A ω u + V u,(u:UnitTorusL2)⟫_ℂ).re) :
    ∃ R, IsDomainInverse (d.A ω + V.toLinearMap.comp UnitTorusDomain.subtype) R ∧
      ‖R‖ ≤ t^2/δ := by
  apply d.solve ω V (div_pos (sq_pos_of_pos ht) hd)
  intro u
  rw [div_mul_eq_mul_div,le_div_iff₀ hd,mul_comm _ δ]
  exact hg u

private theorem grid_measurable (d : Sample Ω) {p : Data} {h : ℝ} {j k : ℕ}
    (hi : ∀ ω, IsDomainInverse (grid p h (d.A ω) j k) (nodes p h d.A j k ω)) :
    Measurable (fun ω => entry p.e (nodes p h d.A j k ω)) := by
  have hr : Measurable (nodes p h d.A j k) :=
    d.inverse_measurable (p.P * p.W j * p.P + (k:ℂ) • scalarStep h) hi
  exact Complex.continuous_re.measurable.comp
    ((innerSL ℂ p.e).measurable.comp (hr.apply_continuousLinearMap p.e))

variable (g : TensorEndpoints r i d f)

theorem screened_bound (ω : Ω) :
    ∃ R, IsDomainInverse (g.symbol.screened (-Real.log (s.r i)) (d.A ω)) R ∧
      ‖R‖ ≤ (s.r i)^2/g.δ :=
  solve_gap d ω (g.symbol.L (-Real.log (s.r i))) (s.hr i) g.positive (g.initial ω)

theorem screened_inverse (ω : Ω) :
    ∃ R, IsDomainInverse (g.symbol.screened (-Real.log (s.r i)) (d.A ω)) R :=
  (g.screened_bound ω).imp fun _ h => h.1

theorem screened_measurable :
    ∃ R : Ω → Operator, Measurable R ∧ ∀ ω,
      IsDomainInverse (g.symbol.screened (-Real.log (s.r i)) (d.A ω)) (R ω) ∧
      ‖R ω‖ ≤ (s.r i)^2/g.δ := by
  choose R hi hb using g.screened_bound
  exact ⟨R,d.inverse_measurable (g.symbol.L (-Real.log (s.r i))) hi,fun ω => ⟨hi ω,hb ω⟩⟩

theorem right_lower (ω : Ω) (u : UnitTorusDomain) :
    g.δ*‖(u:UnitTorusL2)‖^2 ≤
      (s.r i)^2*(⟪g.symbol.screened (-Real.log (s.r i)) (f.A ω) u,(u:UnitTorusL2)⟫_ℂ).re := by
  refine (g.initial ω u).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  simp only [RealAxis.HeatSymbol.screened_apply,inner_add_left,Complex.add_re]
  exact add_le_add (g.increase ω u) le_rfl

theorem localForm (b : Sample Ω) (ω : Ω)
    (hg : ∀ u : UnitTorusDomain, g.δ*‖(u:UnitTorusL2)‖^2 ≤
      (s.r i)^2*(⟪g.symbol.screened (-Real.log (s.r i)) (b.A ω) u,(u:UnitTorusL2)⟫_ℂ).re) :
    Nonempty (LocalForm (s.data i) (s.scalar i) (b.A ω) (s.r i) (s.d i)
      (s.z i) g.δ (gapCost g.δ)) := by
  let L := g.symbol.L (-Real.log (s.r i))
  obtain ⟨R,hR,-⟩ := solve_gap b ω L (s.hr i) g.positive hg
  refine ⟨{
    hr := s.hr i
    hd := s.hd i
    hz := s.hz i
    positive := g.positive
    nonneg := (gapCost_pos g.δ).le
    scalar := (s.scalar_pos i).le
    heat := rfl
    step := rfl
    ref := g.symbol.screened (-Real.log (s.r i)) (b.A ω)
    R := R
    H := s.cap i - L
    reference := hR
    shift := ?_
    refReal := screened_real (real_form b ω) g.symbol _
    refGap := ?_
    real := s.grid_origin_real i _ (real_form b ω)
    lower := ?_ }⟩
  · intro u
    rw [Schedule.grid_origin,RealAxis.HeatSymbol.screened_apply,ContinuousLinearMap.sub_apply]
    dsimp only [L]
    abel
  · intro u
    exact (mul_le_mul_of_nonneg_right (half_le_self g.positive.le) (sq_nonneg _)).trans (hg u)
  · intro u
    rw [Schedule.grid_origin,show (s.data i).P = Phalf (s.r i) (s.hr i) from rfl,Phalf_square]
    exact Bcoer_free g.symbol (s.hr i) (s.hd i) g.positive hg u

theorem finalForm (ω : Ω) :
    Nonempty (FinalForm (s.data i) (s.scalar i) (f.A ω) (s.d i) g.δ) := by
  have he : grid (s.data i) (s.scalar i) (f.A ω) 0 0 =
      f.A ω + (s.cap i).toLinearMap.comp UnitTorusDomain.subtype :=
    LinearMap.ext (s.grid_origin i _ (f.A ω))
  obtain ⟨R,hR,-⟩ := solve_gap f ω (s.cap i) (s.hd i) (half_pos g.positive) (g.terminal ω)
  refine ⟨⟨s.hd i,g.positive,Phalf_inner (s.hr i),R,he.symm ▸ hR,
    s.grid_origin_real i _ (real_form f ω),?_⟩⟩
  intro u
  rw [Schedule.grid_origin]
  exact g.terminal ω u

theorem auxiliary (b : Sample Ω)
    (hg : ∀ ω (u : UnitTorusDomain), g.δ*‖(u:UnitTorusL2)‖^2 ≤
      (s.r i)^2*(⟪g.symbol.screened (-Real.log (s.r i)) (b.A ω) u,(u:UnitTorusL2)⟫_ℂ).re) :
    Auxiliary r i b.A := by
  intro j _
  have bound (k : ℕ) (ω : Ω) :
      Nonempty (Entrance (grid (s.data i) (s.scalar i) (b.A ω) (j+1) k) (r.aux i)) :=
    (g.localForm b ω (hg ω)).some.regular (s.small i)
      (mul_le_mul_of_nonneg_right g.allowance (div_nonneg (sq_nonneg _) (s.hz i).le))
      (j+1) k (Nat.succ_pos j)
  exact ⟨fun k _ => bound k,
    fun k _ => grid_measurable b (fun ω => (bound k ω).some.resolved_spec.1)⟩

include g

theorem left_aux : Auxiliary r i d.A := g.auxiliary d g.initial

theorem right_aux : Auxiliary r i f.A := g.auxiliary f g.right_lower

theorem final : EndLine (s.data i) (s.scalar i) (r.final i) f.A := by
  have hc : 2/g.δ ≤ r.B := (le_mul_of_one_le_right
    (div_nonneg (by norm_num) g.positive.le)
    (le_add_of_nonneg_right (gapCost_pos g.δ).le)).trans g.allowance
  have bound (j : ℕ) (ω : Ω) :
      Nonempty (Entrance (grid (s.data i) (s.scalar i) (f.A ω) j 0) (r.final i)) :=
    (g.finalForm ω).some.regular (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) j
  exact ⟨fun j _ => bound j,
    fun j _ => grid_measurable f (fun ω => (bound j ω).some.resolved_spec.1)⟩

end TensorEndpoints
end Critical.Readout

