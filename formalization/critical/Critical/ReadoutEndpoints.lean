import Critical.FreeReference
import Critical.ReadoutGap
import Critical.HeatSchedule
import Critical.ReadoutForm

/-!
# The two physical endpoints of the readout in §14

The initial hypothesis is the screened anisotropic gap at radius r.
The terminal hypothesis is the isotropic gap at radius d. The real
operators at those radii may differ. Both inverses are constructed on
the actual Fourier domain using their principal part.
-/
noncomputable section
namespace Critical.Readout.Schedule
open FixedMass PAM4D ReadoutHeat
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {c : ℝ}

structure Gapped (s : Schedule c) (i : ℕ) (A : Hamiltonian) (δ : ℝ) where
  principal : Principal A
  real : ∀ u, (⟪A u,(u : UnitTorusL2)⟫_ℂ).im = 0
  a : RealAxis.HeatSymbol
  gap : ∀ u : UnitTorusDomain, δ*‖(u : UnitTorusL2)‖^2 ≤
    (s.r i)^2*(⟪a.screened (-Real.log (s.r i)) A u,(u : UnitTorusL2)⟫_ℂ).re

def cap (s : Schedule c) (i : ℕ) : Operator :=
  freeCorrection 1 ((s.d i)^2) zero_lt_one (sq_pos_of_pos (s.hd i))

def TerminalGap (s : Schedule c) (i : ℕ) (A : Hamiltonian) (δ : ℝ) : Prop :=
  ∀ u : UnitTorusDomain, (δ/2)*‖(u : UnitTorusL2)‖^2 ≤
    (s.d i)^2*(⟪A u + s.cap i u,(u : UnitTorusL2)⟫_ℂ).re

theorem grid_origin (s : Schedule c) (i : ℕ) (h : ℝ) (A : Hamiltonian) (u : UnitTorusDomain) :
    grid (s.data i) h A 0 0 u = A u + s.cap i u := by
  have he : (s.data i).P * (s.data i).W 0 * (s.data i).P = s.cap i := by
    simpa only [Nat.cast_zero,zero_mul,scalarStep,Complex.ofReal_zero,mul_zero,
      zero_smul,neg_zero,add_zero,cap,data] using
      heatData_perturb s.n (s.β*scale i) (s.r i) (s.d i) (s.z i)
        (s.hr i) (s.hd i) (s.sep i) (s.hz i) (X (s.r i)) (realX (s.r i))
        (C (s.r i)) (Cpos (s.r i)) (smooth (s.hr i)) 0
  rw [grid_zero,he]

private theorem solve_gap {A : Hamiltonian} (p : Principal A) {r δ : ℝ}
    (hr : 0 < r) (hp : 0 < δ)
    (hg : ∀ u : UnitTorusDomain, δ*‖(u : UnitTorusL2)‖^2 ≤ r^2*(⟪A u,(u : UnitTorusL2)⟫_ℂ).re) :
    ∃ R, IsDomainInverse A R ∧ ‖R‖ ≤ r^2/δ := by
  apply p.solve (by positivity)
  intro u
  rw [div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm _ δ]
  exact hg u

variable {s : Schedule c} {i : ℕ} {A : Hamiltonian} {δ h : ℝ}

theorem grid_origin_real (s : Schedule c) (i : ℕ) (h : ℝ)
    (ha : ∀ u, (⟪A u,(u : UnitTorusL2)⟫_ℂ).im = 0) (u : UnitTorusDomain) :
    (⟪grid (s.data i) h A 0 0 u,(u : UnitTorusL2)⟫_ℂ).im = 0 := by
  rw [grid_origin,inner_add_left,Complex.add_im,ha,cap,freeCorrection_real (s.hd i),add_zero]

theorem Gapped.localForm (g : s.Gapped i A δ) (hp : 0 < δ) (hh : 0 ≤ h) :
    Nonempty (LocalForm (s.data i) h A (s.r i) (s.d i) (s.z i) δ (gapCost δ)) := by
  let L := g.a.L (-Real.log (s.r i))
  have p : Principal (g.a.screened (-Real.log (s.r i)) A) := g.principal.add L
  obtain ⟨R,hR,-⟩ := solve_gap p (s.hr i) hp g.gap
  refine ⟨{
    hr := s.hr i
    hd := s.hd i
    hz := s.hz i
    positive := hp
    nonneg := (gapCost_pos δ).le
    scalar := hh
    heat := rfl
    step := rfl
    ref := g.a.screened (-Real.log (s.r i)) A
    R := R
    H := s.cap i - L
    reference := hR
    shift := ?_
    refReal := screened_real g.real g.a _
    refGap := ?_
    real := grid_origin_real s i h g.real
    lower := ?_ }⟩
  · intro u
    rw [grid_origin,RealAxis.HeatSymbol.screened_apply,ContinuousLinearMap.sub_apply]
    dsimp only [L]
    abel
  · intro u
    exact (mul_le_mul_of_nonneg_right (half_le_self hp.le) (sq_nonneg _)).trans (g.gap u)
  · intro u
    rw [grid_origin,show (s.data i).P = Phalf (s.r i) (s.hr i) from rfl,Phalf_square]
    exact Bcoer_free g.a (s.hr i) (s.hd i) hp g.gap u

/-- The terminal operator only needs its own gap and real quadratic
form. It need not agree with the operator at the initial endpoint. -/
theorem TerminalGap.finalForm (hf : s.TerminalGap i A δ) (hp : 0 < δ)
    (p : Principal A) (ha : ∀ u, (⟪A u,(u : UnitTorusL2)⟫_ℂ).im = 0) :
    Nonempty (FinalForm (s.data i) h A (s.d i) δ) := by
  have he : grid (s.data i) h A 0 0 = A + (s.cap i).toLinearMap.comp UnitTorusDomain.subtype :=
    LinearMap.ext (grid_origin s i h A)
  have pl : Principal (grid (s.data i) h A 0 0) := by
    rw [he]
    exact p.add _
  have hl (u : UnitTorusDomain) : (δ/2)*‖(u : UnitTorusL2)‖^2 ≤
      (s.d i)^2*(⟪grid (s.data i) h A 0 0 u,(u : UnitTorusL2)⟫_ℂ).re := by
    rw [grid_origin]
    exact hf u
  obtain ⟨R,hR,-⟩ := solve_gap pl (s.hd i) (half_pos hp) hl
  exact ⟨⟨s.hd i,hp,Phalf_inner (s.hr i),R,hR,grid_origin_real s i h ha,hl⟩⟩

theorem Gapped.finalForm (g : s.Gapped i A δ) (hp : 0 < δ) (hf : s.TerminalGap i A δ) :
    Nonempty (FinalForm (s.data i) h A (s.d i) δ) :=
  hf.finalForm hp g.principal g.real

end Critical.Readout.Schedule

