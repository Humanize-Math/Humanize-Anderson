import Critical.ScoreNoiseSupply
import Critical.ScoreNoiseVersion

/-!
# Constructing the chronological Gaussian score from Hilbert-space mean curves

Layer j receives exactly the finite list of earlier coordinates and
the real anchor. The continuous representative follows from the
Hilbert-space integral identity, independently of any insertion test.
-/
noncomputable section
namespace Critical.ScoreNoise
open PAM4D FixedMass MeasureTheory ProbabilityTheory Filter Set Finset Real
open scoped FixedMass NNReal ENNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 450000

variable {T : Type*} [mT : MeasurableSpace T]

def past (j : ℕ) (x : ℕ → T) (i : Fin j) := x i

theorem measurable_past (j : ℕ) : Measurable (past (T := T) j) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply (i:ℕ)

theorem past_independent (P : ProbabilityMeasure T) (j : ℕ) :
    IndepFun (past j) (fun x : ℕ → T => x j) (Seed.product P : Measure (ℕ → T)) := by
  let m (i : ℕ) := MeasurableSpace.comap (fun x : ℕ → T => x i) mT
  have hi : iIndep m (Seed.product P : Measure (ℕ → T)) := Seed.projections_independent P
  have h := indep_iSup_of_disjoint (fun i => (measurable_pi_apply i).comap_le)
    hi (S := Set.Iio j) (T := {j}) (by simp)
  rw [_root_.iSup_singleton] at h
  have hm : Measurable[⨆ i ∈ Set.Iio j, m i] (past (T := T) j) := by
    letI : MeasurableSpace (ℕ → T) := ⨆ i ∈ Set.Iio j, m i
    refine measurable_pi_lambda (past j) ?_
    intro i
    exact Measurable.of_comap_le (le_iSup₂_of_le i.val i.isLt le_rfl)
  exact indep_of_indep_of_le_left h hm.comap_le

theorem prior (j : ℕ) :
    Measurable[history T (j+1)] (fun z : Space T => (past j z.1,z.2)) := by
  have ht : Measurable[history T (j+1)] (@Prod.snd (ℕ → T) ℝ) :=
    Measurable.of_comap_le ((reveal none).trans ((history T).mono
      (Nat.succ_le_succ (Nat.zero_le j))))
  refine Measurable.prodMk ?_ ht
  letI : MeasurableSpace (Space T) := history T (j+1)
  refine measurable_pi_lambda (fun z : Space T => past j z.1) ?_
  intro i
  exact Measurable.of_comap_le ((reveal (some i.val)).trans
    ((history T).mono (Nat.succ_le_succ i.isLt)))

structure Line (T : Type*) [MeasurableSpace T] (n : ℕ) (R : ℝ) where
  m : ∀ j : ℕ, (Fin j → T) × ℝ → RealTorusL2
  h : ∀ j : ℕ, (Fin j → T) × ℝ → RealTorusL2
  mean : ∀ j < n, Measurable (m j)
  direction : ∀ j < n, Measurable (h j)
  bound : ∀ j < n, ∀ x t, ‖h j (x,t)‖ ≤ R
  curve : ∀ j < n, ∀ x, IntegralCurve (fun t => m j (x,t)) (fun t => h j (x,t))

namespace Line
variable {P : ProbabilityMeasure T} {v B : ℝ≥0} {n : ℕ} {R A L : ℝ}
  (d : Line T n R)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure T)) (hv : v ≠ 0)

def run : Process (Seed.product P : Measure (ℕ → T)) W v n R :=
  process W hv (fun j z => d.m j (past j z.1,z.2)) (fun j z => d.h j (past j z.1,z.2))
    (fun j hj => (d.mean j hj).comp (prior j))
    (fun j hj => (d.direction j hj).comp (prior j))
    (fun j hj z => d.bound j hj (past j z.1) z.2)

theorem regular : (d.run W hv).Regular := by
  apply Process.regular
  · intro j hj x
    exact d.curve j hj (past j x)
  · intro j hj
    exact weak_pair W (r := past j) (Z := fun x => x j) (m := d.m j) (h := d.h j)
      (measurable_past j) (measurable_pi_apply j) (Seed.projection_law P j)
      (past_independent P j) (d.mean j hj) (d.direction j hj) (d.bound j hj) (d.curve j hj)

theorem joint : (d.run W hv).ν = ((Seed.product P : Measure (ℕ → T)).prod volume).withDensity
    (fun z => ENNReal.ofReal ((d.run W hv).version z.1 z.2)) :=
  (d.run W hv).version_joint (d.regular W hv)

theorem primitive :
    ∀ᵐ x ∂(Seed.product P : Measure (ℕ → T)), ∀ a b, a ≤ b →
      (d.run W hv).version x b - (d.run W hv).version x a =
        ∫ t in Ioc a b, (d.run W hv).version x t *
          Predictable.total (d.run W hv).Y (n+1) (x,t) :=
  (d.run W hv).version_primitive (d.regular W hv)

theorem realave {M h : ℝ} {F : (ℕ → T) → ℝ → ℝ}
    (hb : (v:ℝ)⁻¹ + n*R^2 ≤ (B:ℝ)) (hA : 2*(B:ℝ)+L+1 ≤ A) (ha : 0 ≤ A)
    (hh : 0 < h) (hs : h*A ≤ 1) (hm : 0 ≤ M)
    (hf : Measurable (Function.uncurry F)) (hF : ∀ x t, F x t ∈ Icc 0 M) :
    let ρ := (Seed.product P : Measure (ℕ → T))
    let p := d.run W hv
    (∫ x, ∫ t, p.density x t * F x t ∂volume ∂ρ) ≤
      2/h * (∫ x, ∫ t, p.density x t * RealAverage.forward h (F x) t ∂volume ∂ρ) +
        h*M*exp (-L) :=
  (d.run W hv).version_realave (d.regular W hv) hb hA ha hh hs hm hf hF

end Line
end Critical.ScoreNoise
