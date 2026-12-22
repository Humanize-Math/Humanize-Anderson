import Critical.OriginKinetic

/-! Initial data on the four independent velocity directions.
The pointwise, mean and cubic costs need not be linear. -/
noncomputable section
namespace Critical.Tangent.Origin
open Lifts Match
set_option maxHeartbeats 370000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {a b g H K M : ℝ} {D : Velocity E → ℝ} {T : Readings E}

/-- Sufficient inequalities for a cost to split over real directions. -/
structure InitialCost (D : Velocity E → ℝ) : Prop where
  add : ∀ x y, D (x+y) ≤ D x + D y
  scale : ∀ (c : ℝ) x, D (c • x) ≤ |c| * D x

structure Columns (D : Velocity E → ℝ) (a b g H K : ℝ) : Prop extends InitialCost D where
  length : D (1,a,b,0) ≤ H
  mass : D (0,1,0,0) ≤ K
  noise : D (0,0,g,0) ≤ K
  matrix : ∀ u, D (0,0,0,u) ≤ K*‖u‖

theorem Columns.eval (h : Columns D a b g H K) (x : Velocity E) :
    D (trial a b g x) ≤ H*|x.1| + K*expense x.2.1 x.2.2.1 ‖x.2.2.2‖ := by
  let v : Velocity E := (1,a,b,0)
  let y : Velocity E := (0,1,0,0)
  let z : Velocity E := (0,0,g,0)
  let u : Velocity E := (0,0,0,x.2.2.2)
  have he : trial a b g x = x.1 • v+x.2.1 • y+x.2.2.1 • z+u := by
    simp [trial,v,y,z,u,mul_comm]
  have hv := (h.scale x.1 v).trans (mul_le_mul_of_nonneg_left h.length (abs_nonneg _))
  have hy := (h.scale x.2.1 y).trans (mul_le_mul_of_nonneg_left h.mass (abs_nonneg _))
  have hz := (h.scale x.2.2.1 z).trans (mul_le_mul_of_nonneg_left h.noise (abs_nonneg _))
  have hu : D u ≤ K*‖x.2.2.2‖ := h.matrix _
  rw [he,expense,abs_norm]
  exact ((h.add _ _).trans (add_le_add
    ((h.add _ _).trans (add_le_add ((h.add _ _).trans (add_le_add hv hy)) hz)) hu)).trans_eq (by ring)

theorem Columns.size (h : Columns D a b g (K*M) K) (x : Velocity E) :
    D (trial a b g x) ≤ K * Readings.size M x :=
  (h.eval x).trans_eq (by unfold Readings.size;ring)

def meanCost (T : Readings E) (x : Velocity E) :=
  ‖T.z 0 x-x.2.2.2‖ + T.F 0 x

theorem mean_cost (h : InitialCost (T.F 0)) : InitialCost (meanCost T) := by
  constructor
  · intro x y
    have hz : T.z 0 (x+y) - (x+y).2.2.2 = (T.z 0 x-x.2.2.2)+(T.z 0 y-y.2.2.2) := by
      simp only [map_add,Prod.snd_add]
      abel
    rw [meanCost,hz,meanCost,meanCost]
    exact (add_le_add (norm_add_le _ _) (h.add x y)).trans_eq (by ring)
  · intro c x
    have hz : T.z 0 (c • x) - (c • x).2.2.2 = c • (T.z 0 x-x.2.2.2) := by
      simp only [map_smul,Prod.smul_snd,smul_sub]
    rw [meanCost,hz,norm_smul,Real.norm_eq_abs,meanCost,mul_add]
    exact add_le_add le_rfl (h.scale c x)

theorem initial_of_columns {p : Budget} (hm : 0 ≤ M)
    (hs : Partials (T.m 0) (T.b 0) p.C p.g p.ε)
    (hd : Columns (T.D 0) a b p.g (p.C*M) p.C)
    (hf : Columns (meanCost T) a b p.g (p.A*p.g*M) p.ε)
    (hu : Columns (T.U 0) a b p.g (p.A*p.g^3*M) (p.A*p.g^3)) :
    T.Initial p M a b := by
  refine ⟨hm,hs,hd.size,?_,hu.size⟩
  intro x
  have he : (trial a b p.g x).2.2.2 = x.2.2.2 := rfl
  have hh := hf.eval x
  rw [meanCost,he] at hh
  exact hh.trans_eq (by ring)

end Critical.Tangent.Origin
