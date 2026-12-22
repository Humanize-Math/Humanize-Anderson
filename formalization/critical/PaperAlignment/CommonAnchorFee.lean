import PaperAlignment.CommonAnchorLayer

/-! Resolvent comparison at an arbitrary common measurement matrix. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonAnchorFeeUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {q' : Plan β} {m' : Method q'.setup}
variable {b : Course (Space Ω) m'} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open MatrixSmoothing
variable {σ A : ℝ} {hσ : 0 < σ} {hu : σ ≤ 1}

variable {f : UnitTorus → UnitTorusL2} {U : Reference y} {V : Reference z} {γ : ℝ}

variable {p : UnitTorus × UnitTorus}

theorem Schedule.anchor_absolute_layer (s : Schedule W a n M)
    (ht : y.s = z.s) (hs : y.S ≤ 1) (ha : U.heat = V.heat)
    (k : ℕ) (hk : PointwisePrice (supply P) (sheet W a n k) (price (a.r.t (k+1))))
    {r : ℝ} (hr : 0 < r) (he : y.S = r^2) (hγ : 0 < γ)
    (hD : weight (shade γ r p.1) ≤ D*r^4)
    (hy : Shield.Spatial.AnchorEnveloped P U hσ hu γ r M (a.r.t (k+1)) n
       (a.r.pos (k+1)) s.pos p.1)
    (hz : Shield.Spatial.AnchorEnveloped P V hσ hu γ r M (a.r.t (k+1)) n
       (a.r.pos (k+1)) s.pos p.2) :
    (∫ w, ‖s.anchorInsertion U V (leg U.heat hσ hu y.positive) w p k‖ ∂supply P) ≤
      layerPrice β (σ/2) y.S (a.r.t (k+1)) q.setup.M M D := by
  obtain ⟨E,hE,hp,hy⟩ := hy
  obtain ⟨E',hE',hp',hz⟩ := hz
  let τ := a.r.t (k+1)
  have hτ : 0 < τ := a.r.pos _
  have hL := q.setup.nonneg
  have hS := y.positive
  let b := sheet W a n k
  let T := Real.exp (β*M/50)
  let A := q.setup.M/τ/y.S*T^2
  have hA : 0 ≤ A := by unfold A; positivity
  have hi := s.anchor_insert_integrable U V ht (anchorLegBound U hσ hu hs) p k
  have hg := (marked_int (μ := supply P) b hγ hr p.1).const_mul A
  have hh (w) (_ : w ∉ E) (_ : w ∉ E') :
      ‖s.anchorInsertion U V (leg U.heat hσ hu y.positive) w p k‖ ≤
      A*markedWeight b γ r p.1 w := by
    have hu' := hy w (by assumption)
    have hv' := hz w (by assumption)
    have hs' : y.S = z.S := by rw [Contact.S,Contact.S,ht]
    rw [s.normalized_anchor hσ hu ha hs']
    unfold A
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (mask_pair b w p.1 hγ hr (Real.exp_pos _).le
      hu' ?_) (div_nonneg (div_nonneg hL hτ.le) hS.le)
    filter_upwards [hv'] with u h
    exact h.trans (mul_le_of_le_one_right (Real.exp_pos _).le (shade_range hγ hr p.2 u).2)
  have hv := exceptional_average hi hg (by positivity)
    (fun w => s.anchor_insert_absolute (hσ := hσ) (hu := hu) U V ht hs p w k)
    (fun w => mul_nonneg hA (marked_range b hγ hr p.1 w).1) hE hE' hp hp' hh
  rw [integral_const_mul] at hv
  have hcost := (marked_le b hk hγ hr p.1).trans
    (mul_le_mul_of_nonneg_left hD (Real.exp_pos _).le)
  refine hv.trans ((add_le_add (mul_le_mul_of_nonneg_left hcost hA) le_rfl).trans_eq ?_)
  unfold A T layerPrice τ
  rw [he]
  have hβ := q.beta
  have hτ' := a.r.pos (k+1)
  generalize a.r.t (k+1) = t at hτ' ⊢
  field_simp
  ring

end Critical.Shield.Reset
