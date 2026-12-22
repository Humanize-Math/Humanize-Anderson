import Critical.TransitArcLowRate

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Coordinates ProbabilityTheory Topology PAM4D Trajectory
open scoped NNReal
set_option maxHeartbeats 320000

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {N C D E ε : ℝ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {V W : Grid 4 → Ω → ℝ} {F : Y → Grid 4 → Ω → ℝ} {x v : Y}

/-- Only the scalar clock is extended. Every matrix coordinate stays unchanged. -/
structure ClockExtension where
  D : ℝ
  C : ℝ
  positive : 0 < D
  large : 1 ≤ C
  read : Fast → Fast
  measured : EqOn coordinates read (box D)
  matrix : ∀ a, (read a).2 = a.2
  lip : ∀ a b, dist (read a) (read b) ≤ C*dist a b

namespace ClockExtension

theorem exists_for (hd : 0 < D) : ∃ f : ClockExtension, f.D = D := by
  obtain ⟨C,hc⟩ := control_exists hd
  let c : ℝ≥0 := ⟨C,zero_le_one.trans hc.large⟩
  have hh : LipschitzOnWith c (fun a => (coordinates a).1) (box D) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have he : dist (coordinates x) (coordinates y) ≤ C*dist x y := by
      rw [dist_eq_norm,dist_eq_norm]
      exact hc.change hx hy
    rw [Prod.dist_eq] at he
    exact (le_max_left _ _).trans he
  obtain ⟨f,hf,he⟩ := hh.extend_real
  refine ⟨⟨D,C,hd,hc.large,fun a => (f a,a.2),?_,fun _ => rfl,?_⟩,rfl⟩
  · intro a ha
    exact Prod.ext (he ha) rfl
  intro a b
  rw [Prod.dist_eq]
  refine max_le (hf.dist_le_mul a b) (le_trans ?_ (le_mul_of_one_le_left dist_nonneg hc.large))
  rw [Prod.dist_eq]
  exact le_max_right _ _

variable (a : ClockExtension)

def value (N : ℝ) (u : Fast) := N • a.read u

theorem in_box {u : Fast} (hu : u ∈ box a.D) :
    a.value N u = scaleReading N u := by rw [value,← a.measured hu]; rfl

theorem distance (hn : 0 < N) (u z : Fast) :
    dist (a.value N u) (a.value N z) ≤ N*a.C*dist u z := by
  rw [value,value,dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hn,
    ← dist_eq_norm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (a.lip _ _) hn.le

theorem low (h : LowChange μ N V W ε) (hn : 0 < N) :
    dist (a.value N (raw μ N 0 V)) (a.value N (raw μ N 0 W)) ≤ N*a.C*ε :=
  (a.distance hn _ _).trans (mul_le_mul_of_nonneg_left (h.dist_raw hn)
    (mul_nonneg hn.le (zero_le_one.trans a.large)))

omit [NormedSpace ℝ Y] in
theorem near {f : Y → Fast} (hn : 0 < N) (hf : NearLip f x) :
    NearLip (fun z => a.value N (f z)) x := by
  have hc := zero_lt_one.trans_le a.large
  obtain ⟨K,hK,S,hS,hf⟩ := hf
  refine ⟨N*a.C*K,by positivity,S,hS,fun y hy z hz => ?_⟩
  exact (a.distance hn _ _).trans
    ((mul_le_mul_of_nonneg_left (hf y hy z hz) (by positivity : 0 ≤ N*a.C)).trans_eq
      (mul_assoc _ _ _).symm)

theorem rate (h : LowRate μ N F x v ε) (hn : 0 < N) (he : N*a.C*ε ≤ E) :
    Ray (fun z => a.value N (raw μ N 0 (F z))) x v E := by
  intro r hE
  have hn' := mul_pos hn (zero_lt_one.trans_le a.large)
  have he' : ε < r/(N*a.C) := (lt_div_iff₀ hn').mpr ((mul_comm _ _).trans_lt (he.trans_lt hE))
  filter_upwards [h.ray hn _ he'] with u h₁
  refine (a.distance hn _ _).trans ((mul_le_mul_of_nonneg_left h₁ hn'.le).trans_eq ?_)
  rw [← mul_assoc,mul_div_cancel₀ _ hn'.ne']

end ClockExtension
end Critical.LinearFlow.Meter
