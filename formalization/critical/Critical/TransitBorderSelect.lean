import Critical.TransitBorderGrid

noncomputable section
namespace Critical.Shield.Method.Vary.Border
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open Critical.Collar
open scoped FixedMass NNReal InnerProductSpace
local instance transitBorderSelectInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 740000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i ι : Cutoff)
  {β N n L B : ℝ} {q : Plan β}
  (m : Method q.setup) (r : Mesh q.setup N (micro L B ι))
  (c : ℝ) (hn : 0 < n)
  (j : ℕ) (t : Fin (r.tiles j).n) {p₀ : ℝ} (hp : p₀ ∈ Set.Icc (0:ℝ) 1)
  {G : KineticMatrix} (hG : matrixCube G (1/8))


variable (e : Constants m (enlarge (m.separation φ L B)))

theorem support_bound (hl : 0 ≤ L) (hb : 0 < B) (hg : Facts m φ N i ι n L B) (hj : j < r.k) :
    i.ε * φ.radius ≤ m.lineRadius φ ι r n j :=
  (mul_le_mul_of_nonneg_right hg.cutoff φ.radius_nonneg).trans
    (domain m φ ι r hl hb hg.rate.large j hj)

theorem padding_bound (hl : 0 ≤ L) (hb : 0 < B) (hg : Facts m φ N i ι n L B) (hj : j < r.k) :
    2*(m.cellRadius r n j + m.padding φ i r j) ≤
      m.separation φ L B * n * Real.sqrt (r.t (j+1)) :=
  (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (max_le_max (mul_le_mul_of_nonneg_right hg.cutoff φ.radius_nonneg) le_rfl))
      (by norm_num : (0:ℝ) ≤ 2)).trans (m.separation_bound φ ι r hl hb hg.rate.large j hj)

variable {c}
theorem initial (hl : 0 ≤ L) (hb : 0 < B) (hg : Facts m φ N i ι n L B)
    (hm : |c-1| ≤ L/i.ε^2) :
    micro L B ι*(|c-1| + B/i.ε^2) ≤ 1/8 :=
  (mul_le_mul_of_nonneg_left (add_le_add hm le_rfl) (micro_pos hl hb ι).le).trans hg.initial

open ScoreNoise in
def replay (hl : 0 ≤ L) (hb : 0 < B) (hg : Facts m φ N i ι n L B) (hj : j < r.k)
    (hP : normalized m) (z : UnitTorus) (c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol)
    (f : FieldSample) : Replay (e.pars hg.rate.large (r.pos (j+1))) m r j where
  i := i
  B := B
  c := c
  d := d
  a := a
  rest := f
  profile := φ.coordinateProfile i.positive
    (direction z (m.lineRadius φ ι r n j) (Real.sqrt (r.t (j+1)/2)))
  center := z
  radius := 17*m.lineRadius φ ι r n j
  localized := by
    obtain ⟨hresp⟩ := Collar.response φ z i.positive (support_bound φ i ι m r j hl hb hg hj)
      (Real.sqrt (r.t (j+1)/2))
    exact Method.profile_support i hresp (Constants.line_pos m φ ι r j (zero_lt_one.trans_le hg.rate.large))
  size := by
    intro x
    obtain ⟨hresp⟩ := Collar.response φ z i.positive (support_bound φ i ι m r j hl hb hg hj)
      (Real.sqrt (r.t (j+1)/2))
    refine (Method.profile_size i hresp hg.rate.last x).trans ?_
    have ht := r.pos (j+1)
    rw [Real.sq_sqrt (half_pos ht).le,e.operator_rate,show (r.t (j+1)/2)⁻¹ = 2/r.t (j+1)
      by rw [inv_div]]
    exact div_le_div_of_nonneg_right e.scale ht.le
  probes := fun k hk => hP _ (Real.sqrt_pos.mpr (r.pos _))
    (Real.sqrt_le_one.mpr (r.unit _ (Nat.le_trans (Nat.succ_le_succ hk) hj)))
  reach := fun k hk => e.covers hg.rate.large (r.pos (j+1))
    (r.increasing (Nat.succ_le_succ hk) hj)
  threshold := rfl
  cutoff := rfl


end Critical.Shield.Method.Vary.Border
