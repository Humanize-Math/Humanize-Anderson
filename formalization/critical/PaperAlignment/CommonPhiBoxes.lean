import PaperAlignment.CommonPhiPair
import PaperAlignment.CommonPhiKernel

/-! A single anisotropic insertion costs at most 64 M/n². The mesh
budget therefore controls the full accumulated perturbation at the
actual testing time. The bare matrix and the screening reference are
independent arguments throughout. -/
noncomputable section
namespace Critical.Shield.Prescribed.Phi
open PAM4D FixedMass MeasureTheory Modes Seed Filter Set Topology
open ProbabilityTheory
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate
local instance commonPhiBoxesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 800000

local notation "X" => Coordinates 4
variable {G : KineticMatrix} {σ t n : ℝ}


theorem correction_moment (hG : matrixCube G (1/8)) {M : ℝ} (hM : 0 ≤ M)
    (ht : 0 < t) (hn : 0 < n) (m : C(UnitTorus, ℝ)) (hb : ∀ x, m x ∈ Set.Icc (0:ℝ) 1) :
    HasMoment (Screen.correction M t (operator hG ht hn) (Screen.multiplication m)) (64*M/n^2) := by
  have he (z) : ‖kernel G t n z‖ ≤ profile G (t/n^2) (z.2-z.1) := by
    rw [kernel,norm_mul,Complex.norm_real,Real.norm_of_nonneg (radial_range _ _).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (radial_range _ _).2
  have h := masked_heat hG (heatTime ht hn) (kernel_continuous hG ht hn).measurable
    (tsum_nonneg fun k => norm_nonneg (symbol G (t/n^2) k)) (kernel_bound hG ht hn) he m hb
  have h' := h.smul (div_nonneg hM ht.le)
  rw [show M/t*(64*(t/n^2)) = 64*M/n^2 by
    rw [show M/t * (64 * (t/n^2)) = M*64/n^2 * (t/t) by ring,
      div_self ht.ne',mul_one,mul_comm M]] at h'
  rw [realization]
  exact h'

variable {Z : Type} [MeasurableSpace Z] {β τ N : ℝ} {s : Setup β}
  (f : Rule Z) (r : Mesh s N τ) (hG : matrixCube G (1/8)) (hn : 0 < n)
  (d : Sample Z) (z : Z)

theorem accumulated (j : ℕ) :
    HasMoment ((stage f r hG hn d j).V z - d.V z) ((j:ℝ)*(64*s.M/n^2)) := by
  induction j with
  | zero =>
    rw [stage,sub_self,Nat.cast_zero,zero_mul]
    exact HasMoment.zero
  | succ j ih =>
    let l := stage f r hG hn d j
    have hu : HasMoment (change f r hG hn d z j).U (64*s.M/n^2) :=
      correction_moment hG s.nonneg (r.pos (j+1)) hn (f.m j l z) (f.range j l z)
    rw [Nat.cast_succ,add_mul,one_mul]
    change HasMoment (l.V z + (change f r hG hn d z j).U - d.V z) _
    rw [add_sub_right_comm]
    exact ih.add hu

theorem layer_moment (m : Method s) (fit : Fits s N n m.width.B) (j : ℕ) (hj : j < r.k) :
    let l := stage f r hG hn d j
    let u := change f r hG hn d z j
    HasMoment ((l.V z + u.U - d.V z) + Screen.corr (matrixHeat G hG) (r.t (j+1))) (1+m.D) := by
  have hM := s.nonneg
  have hcost : ((j+1:ℕ):ℝ)*(64*s.M/n^2) ≤ 1 :=
    (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hj).trans r.count) (by positivity)).trans fit.loss
  exact ((accumulated f r hG hn d z (j+1)).mono hcost).add
    (m.moment hG (r.pos (j+1)) (r.unit (j+1) hj))

theorem boxes (m : Method s) (η : ℕ → Z → C(UnitTorus,ℝ))
    (hf : ∀ j l, f.m j l = (m.rawTest r (matrixHeat G hG) n j l).mask
      m.d (Real.sqrt_pos.mpr (r.pos (j+1))) (η j))
    (fit : Fits s N n m.width.B) {H : KineticMatrix} (hH : matrixCube H (1/8))
    (hg : d.ref.D = (matrixKinetic H hH).D)
    (hv : ∀ (χ : C(UnitTorus, ℂ)) u, d.V z (torusMultiplication χ u) =
      torusMultiplication χ (d.V z u)) :
    Geometry f r hG hn d z := by
  intro j hj
  let l := stage f r hG hn d j
  let w := Real.sqrt (r.t (j+1))
  let a := matrixHeat G hG
  let F := (m.probes w).run l a (r.t (j+1)) (m.C*n*w) z
  have hk : (change f r hG hn d z j).K =
      Screen.multiplication ((m.rawTest r a n j l).mask m.d
        (Real.sqrt_pos.mpr (r.pos (j+1))) (η j) z) := by
    change Screen.multiplication (f.m j l z) = _
    rw [hf]
  exact Width.boxes (u := change f r hG hn d z j) (a := a)
    m.width (mul_pos (by norm_num) s.pos) (r.pos (j+1)) le_rfl (fit.patch r (j+1) hj)
    d l z (congrArg Kinetic.D (principal f r hG hn d j)) hH hg hv
    (layer_moment f r hG hn d z m fit j hj) m.d (η j) (m.rawTest r a n j l)
    hk m.H F (fun _ => rfl)

#print axioms correction_moment
#print axioms boxes
end Critical.Shield.Prescribed.Phi
