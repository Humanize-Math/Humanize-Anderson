import Critical.CollarLayouts
import Critical.CollarComparison

/-! No form, cutoff or source estimates are inputs to this
comparison. The two samples agree with the reference on functions
supported outside the refreshed ball. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
open Profile
variable {q : Radius} {E : Set UnitTorus} {z : UnitTorus} {r : ℝ}

theorem Plateau.restricts (p : Plateau P q E) (he : E ⊆ Metric.closedBall z r) :
    Cube.Restricts P z r := by
  have ha (u : UnitTorusL2) : ∀ᵐ x ∂(volume : Measure UnitTorus), ‖P u x‖ ≤ ‖u x‖ := by
    filter_upwards [p.acts u] with x hx
    rw [hx,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (p.norm x)
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_,fun u => ?_⟩
  · rw [one_mul]
    exact Lp.norm_le_norm_of_ae_le (ha u)
  · filter_upwards [ha u,p.acts u] with x hx hy
    refine ⟨hx,fun h => ?_⟩
    rw [hy,p.zero x (fun h' => not_le_of_gt h (Metric.mem_closedBall.mp (he h'))),zero_mul]

def Exterior (A B : Readout.Hamiltonian) (z : UnitTorus) (r : ℝ) :=
  ∀ u : UnitTorusDomain,
    (∀ᵐ x ∂(volume : Measure UnitTorus), dist x z ≤ r → (u:UnitTorusL2) x = 0) → A u = B u

theorem Exterior.high {R : ℝ} (h : Exterior A B z R)
    (hr : 0 < r) (hu : r ≤ 1) (hs : 2*Real.pi*R < r) :
    ∀ u : UnitTorusDomain, High (radius z r) 1 u → A u = B u := by
  intro u hv
  apply h
  filter_upwards [hv] with x hx he
  exact hx (near z hr hu x ((mul_le_mul_of_nonneg_left he (by positivity)).trans_lt hs))

def speed (w : ℝ) (A : Readout.Hamiltonian) : Prop :=
  ∀ q : Radius, (∀ x y, |q x-q y| ≤ (1/w)*dist x y) → Propagation A q

def loss (D : ℝ) := 4*(6+D)

variable {Z : Type} [MeasurableSpace Z]

theorem annulus :
    ∃ B : ℝ, 0 < B ∧ ∀ {w r R D : ℝ}, 0 < w → B*w ≤ r → r ≤ 1 →
      2*Real.pi*R < r → 0 ≤ D →
      ∀ (b b' c : Sample Z) (ω : Z) (z : UnitTorus)
        {P : UnitTorusOperator} {E : Set UnitTorus},
      Plateau P (radius z r) E → ‖P‖ ≤ 1 →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)),
      c.ref.D = (matrixKinetic G hG).D → Decay.Prepared (c.V ω) w D →
      speed w (c.A ω) → Positive (boost (c.A ω) (w^2)) →
      Exterior (b.A ω) (c.A ω) z R → Exterior (b'.A ω) (c.A ω) z R →
      ∃ s : Geometry (c.A ω) P (w^2) (loss D+3) (Real.sqrt (1+2*loss D)),
        s.Same (b.A ω) ∧ s.Same (b'.A ω) := by
  obtain ⟨B,hB,h⟩ := layouts
  refine ⟨B,hB,?_⟩
  intro w r R D hw hr hu hs hd b b' c ω z P E p hp G hG he hv hf hg ha ha'
  obtain ⟨hq,k,hk,hc,⟨s⟩⟩ := h hw hr z
  have ht := (mul_pos hB hw).trans_le hr
  have hD : 0 ≤ loss D := by unfold loss; positivity
  have hm := allowance c ω hG he hw hv hd hk hc
  exact ⟨s.geometry p hp hD (c.symmetric ω) (hf _ hq) hm hg,
    s.same p hp hD (c.symmetric ω) (hf _ hq) hm hg (ha.high ht hu hs),
    s.same p hp hD (c.symmetric ω) (hf _ hq) hm hg (ha'.high ht hu hs)⟩

end Critical.Collar
