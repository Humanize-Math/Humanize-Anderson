import Critical.AnnulusPowerContraction

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance highRemoteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}


open RealAxis RealAxis.HeatSymbol Alarm.Mass Trajectory.FirstContact Decay
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}
open Alarm Readout Pulse Screen.CutHeat Reset Method.MeanPath Seed
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {L A N M ξ T τ w : ℝ} {q : Plan β} {m : Method q.setup}
  {r d η K ρ : ℝ} {a : Course (Space Ω) m}
  {z : Space Ω} {l : ℕ} {u : UV}
  {o : Optic (Space Ω) β} {hG : matrixCube G (1/8)}


theorem cost16_zero : cost16 s κ 0 = 0 := by simp [cost16,sixteen,W]

theorem cost16_triangle (s κ : ℝ) (u v w : UV) :
    cost16 s κ (u-w) ≤ cost16 s κ (u-v) + cost16 s κ (v-w) := by
  convert cost16_add s κ (u-v) (v-w) using 2
  abel

theorem cost16_cropped (ht : 0 < t) (hn : 0 < N) (u : UV) :
    cost16 s κ (Sync.heat ht hn u) ≤ cost16 s κ u := by
  obtain ⟨v,hv⟩ := magnitude u
  have hσ := div_pos ht (sq_pos_of_pos hn)
  have hi : ∀ᵐ y ∂ν, ‖v y‖ ≤ ‖u y‖ := by
    filter_upwards [hv] with y hy
    rw [hy,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  rw [Sync.heat,operator]
  exact (cost16_mono (heat_dominates hσ _ _ _ (fun z =>
    (kernel_norm_le _ (χ_range t) z).trans_eq (heat_norm _ _)) hv)).trans
      ((cost16_heat _ _ hσ.le _).trans (cost16_mono hi))

theorem cost16_mask (m : C(UnitTorus,ℝ)) (hm : ∀ x, m x ∈ Set.Icc (0:ℝ) 1) (u : UV) :
    cost16 s κ (Screen.multiplication m u) ≤ cost16 s κ u :=
  sixteen_mono (W_cts _ _ _) (fun x => W_nn x _ _ _) (fun x => W_mask m hm u x s κ)

theorem cost16_far (ht : 0 < t) (hn : 0 < N) (hM : 0 ≤ M) (m : C(UnitTorus,ℝ))
    (hm : ∀ x, m x ∈ Set.Icc (0:ℝ) 1) (u : UV) :
    cost16 s κ (Screen.correction M t (Sync.heat ht hn) (Screen.multiplication m) u) ≤
      M/t*cost16 s κ u := by
  have hc := div_nonneg hM ht.le
  let v := Sync.heat ht hn (Screen.multiplication m (Sync.heat ht hn u))
  have he (x : UnitTorus) :
      W x s κ (((M/t:ℝ):ℂ) • v) = M/t * W x s κ v := by
    rw [W,W,map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg hc]
  rw [Screen.correction,cropped_sym,ContinuousLinearMap.smul_apply]
  change cost16 s κ (((M/t:ℝ):ℂ) • v) ≤ _
  rw [cost16]
  simp_rw [he]
  rw [sixteen_scale (W_cts s κ v) hc]
  exact mul_le_mul_of_nonneg_left ((cost16_cropped ht hn _).trans
    ((cost16_mask m hm _).trans (cost16_cropped ht hn _))) hc

theorem cost16_interval (r : Mesh q.setup N τ) (U : ℕ → UnitTorusL2)
    (hj : j ≤ r.k) (hh : i ≤ j) (ht : 0 < t) (hA : 0 ≤ A)
    (ha : ∀ l, i ≤ l → l < j → t ≤ r.t (l+1))
    (h : ∀ l, i ≤ l → l < j → cost16 s κ (U (l+1) - U l) ≤ A/r.t (l+1)) :
    cost16 s κ (U j-U i) ≤ feeFactor q*A/t := by
  let c := A/q.setup.g
  have hg := q.setup.ratio
  have hc : 0 ≤ c := by unfold c; positivity
  have h₁ (l : ℕ) (hl : i+1 ≤ l) (hl' : l < j) :
      cost16 s κ (U l-U (i+1)) ≤ c/r.t (i+1) - c/r.t l := by
    induction hl with
    | refl => simp [cost16_zero]
    | @step l hi ih =>
      have hd : A/r.t (l+1) ≤ c/r.t l - c/r.t (l+1) := by
        rw [le_sub_iff_add_le,← add_div,div_le_div_iff₀ (r.pos _) (r.pos _),
          ← r.full _ (hl'.trans_le hj),
          show A+c = c*(1+q.setup.g) by
            rw [mul_add,mul_one,show c*q.setup.g = A from div_mul_cancel₀ _ hg.ne']
            ring, mul_assoc]
      have h₂ := (h l (Nat.le_of_succ_le hi) (Nat.lt_of_succ_lt hl')).trans hd
      exact (cost16_triangle s κ (U (l+1)) (U l) (U (i+1))).trans ((add_le_add h₂
        (ih (Nat.lt_of_succ_lt hl'))).trans_eq (by ring))
  rcases hh.eq_or_lt with he|hl
  · rw [he,sub_self,cost16_zero]
    have := feeFactor_pos q
    positivity
  have h₂ (l : ℕ) (hl : i ≤ l) (hl' : l < j) :
      cost16 s κ (U (l+1)-U l) ≤ A/t :=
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
    refine (cost16_triangle s κ (U (j+1)) (U j) (U i)).trans ?_
    have ht' := (cost16_triangle s κ (U j) (U (i+1)) (U i)).trans
      (add_le_add hw (h₂ i le_rfl hl))
    exact (add_le_add (h₂ j (by omega) (by omega)) ht').trans_eq (by ring)


theorem cost16_remote (h : ∀ i, (a.pre i).ref.D = a.a.D) (p : Schedule W₀ a N M) (hj : j ≤ a.r.k)
    (hs : 0 < s) (u : UnitTorusDomain) :
    cost16 s κ ((a.pre j).A z u - (a.pre (lastAt a.r j (s^2*N^2))).A z u) ≤
      leak q N * (cost16 s κ u/s^2) := by
  have hn := p.pos
  have hM := q.setup.nonneg
  have hu := cost16_nn s κ u
  have he : leak q N * (cost16 s κ u/s^2) =
      feeFactor q*(q.setup.M*cost16 s κ u)/(s^2*N^2) := by unfold leak; ring
  rw [he]
  refine cost16_interval a.r (fun l => (a.pre l).A z u) hj (last_le _ _ _)
    (by positivity) (by positivity) (fun l hl hl' => (last_lt (Nat.lt_succ_of_le hl) hl').le) ?_
  intro l _ _
  rw [single h p]
  exact (cost16_far (a.r.pos _) hn hM _ ((sheet W₀ a N l).range z) _).trans_eq (by ring)

end Critical.Shield.Spatial.Quartic
