import Critical.SpatialCut

/-! Geometric summation of the actual changes in each prefix, including
the potentially short terminal interval. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Reset Method.MeanPath
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}

def feeFactor (q : Plan β) := 2+1/q.setup.g

theorem feeFactor_pos (q : Plan β) : 0 < feeFactor q := by
  have := q.setup.ratio
  unfold feeFactor
  positivity

theorem W_triangle (x : UnitTorus) (s κ : ℝ) (u v w : UnitTorusL2) :
    W x s κ (u-w) ≤ W x s κ (u-v) + W x s κ (v-w) := by
  convert W_add x s κ (u-v) (v-w) using 2
  abel

theorem interval_charge (r : Mesh q.setup N τ) (U : ℕ → UnitTorusL2)
    (hj : j ≤ r.k) (hh : i ≤ j) (ht : 0 < t) (hA : 0 ≤ A)
    (ha : ∀ l, i ≤ l → l < j → t ≤ r.t (l+1))
    (h : ∀ l, i ≤ l → l < j → W x s κ (U (l+1) - U l) ≤ A/r.t (l+1)) :
    W x s κ (U j-U i) ≤ feeFactor q*A/t := by
  let c := A/q.setup.g
  have hg := q.setup.ratio
  have hc : 0 ≤ c := by unfold c; positivity
  have h₁ (l : ℕ) (hl : i+1 ≤ l) (hl' : l < j) :
      W x s κ (U l-U (i+1)) ≤ c/r.t (i+1) - c/r.t l := by
    induction hl with
    | refl => simp [W]
    | @step l hi ih =>
      have hd : A/r.t (l+1) ≤ c/r.t l - c/r.t (l+1) := by
        rw [le_sub_iff_add_le,← add_div,div_le_div_iff₀ (r.pos _) (r.pos _),
          ← r.full _ (hl'.trans_le hj),
          show A+c = c*(1+q.setup.g) by
            rw [mul_add,mul_one,show c*q.setup.g = A from div_mul_cancel₀ _ hg.ne']
            ring, mul_assoc]
      have h₂ := (h l (Nat.le_of_succ_le hi) (Nat.lt_of_succ_lt hl')).trans hd
      exact (W_triangle _ _ _ _ (U l) _).trans ((add_le_add h₂
        (ih (Nat.lt_of_succ_lt hl'))).trans_eq (by ring))
  rcases hh.eq_or_lt with he|hl
  · rw [he,sub_self,W,map_zero,norm_zero]
    have := feeFactor_pos q
    positivity
  have h₂ (l : ℕ) (hl : i ≤ l) (hl' : l < j) :
      W x s κ (U (l+1)-U l) ≤ A/t :=
    (h l hl hl').trans (div_le_div_of_nonneg_left hA ht (ha l hl hl'))
  have hx : feeFactor q*A/t = A/t + c/t + A/t := by unfold feeFactor c; ring
  rw [hx]
  cases j with
  | zero => omega
  | succ j =>
    by_cases he : j = i
    · subst j
      exact (h₂ i le_rfl hl).trans (le_add_of_nonneg_left (by positivity))
    have hw := ((h₁ j (by omega) (by omega)).trans
      (sub_le_self _ (div_nonneg hc (r.pos _).le))).trans
      (div_le_div_of_nonneg_left hc ht (ha i le_rfl hl))
    refine (W_triangle _ _ _ _ (U j) _).trans ?_
    have ht' := (W_triangle x s κ (U j) (U (i+1)) (U i)).trans
      (add_le_add hw (h₂ i le_rfl hl))
    exact (add_le_add (h₂ j (by omega) (by omega)) ht').trans_eq (by ring)

theorem principal (h : a.Origin W₀ φ L B) (i : ℕ) : (a.pre i).ref.D = a.a.D := by
  obtain ⟨G,hG,h₁,h₂⟩ := h.represent i
  rw [h₁,h₂,matrixKinetic_eq_heat]

theorem single (h : ∀ i, (a.pre i).ref.D = a.a.D) (p : Schedule W₀ a n M)
    (z : Space Ω) (u : UnitTorusDomain) (i : ℕ) :
    (a.pre (i+1)).A z u - (a.pre i).A z u =
      Screen.correction q.setup.M (a.r.t (i+1)) (Sync.heat (a.r.pos (i+1)) p.pos)
        (Screen.multiplication ((sheet W₀ a n i).m z)) (u:UnitTorusL2) := by
  rw [Sample.apply,Sample.apply,h,h,p.update,
    ContinuousLinearMap.add_apply]
  abel

theorem remote (h : ∀ i, (a.pre i).ref.D = a.a.D) (p : Schedule W₀ a n M) (hj : j ≤ a.r.k)
    (hs : 0 < s) (hT : 0 ≤ T) (u : UnitTorusDomain)
    (hh : ∀ y, W y s κ u ≤ s^2*T) :
    W x s κ ((a.pre j).A z u - (a.pre (lastAt a.r j (s^2*n^2))).A z u) ≤
      feeFactor q*q.setup.M/n^2*T := by
  have hn := p.pos
  have hM := q.setup.nonneg
  have he : feeFactor q*q.setup.M/n^2*T =
      feeFactor q*(q.setup.M*(s^2*T))/(s^2*n^2) := by field_simp; ring
  rw [he]
  refine interval_charge a.r (fun l => (a.pre l).A z u) hj (last_le _ _ _)
    (by positivity) (by positivity) (fun l hl hl' => (last_lt (Nat.lt_succ_of_le hl) hl').le) ?_
  intro l _ _
  rw [single h p]
  exact (W_far (a.r.pos _) hn hM _ ((sheet W₀ a n l).range z) hh x).trans_eq (by ring)

end Critical.Shield.Spatial
