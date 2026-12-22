import PaperAlignment.PowerCost

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance evenRemoteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
open Moment
variable (eP : ℕ) {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}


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


theorem costEven_zero : costEven eP s κ 0 = 0 := by simp [costEven,surfaceEven,W]

theorem costEven_triangle (s κ : ℝ) (u v w : UV) :
    costEven eP s κ (u-w) ≤ costEven eP s κ (u-v) + costEven eP s κ (v-w) := by
  convert costEven_add eP s κ (u-v) (v-w) using 2
  abel

theorem costEven_cropped (ht : 0 < t) (hn : 0 < N) (u : UV) :
    costEven eP s κ (Sync.heat ht hn u) ≤ costEven eP s κ u := by
  obtain ⟨v,hv⟩ := magnitude u
  have hσ := div_pos ht (sq_pos_of_pos hn)
  have hi : ∀ᵐ y ∂ν, ‖v y‖ ≤ ‖u y‖ := by
    filter_upwards [hv] with y hy
    rw [hy,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  rw [Sync.heat,operator]
  exact (costEven_mono eP (heat_dominates hσ _ _ _ (fun z =>
    (kernel_norm_le _ (χ_range t) z).trans_eq (heat_norm _ _)) hv)).trans
      ((costEven_heat eP _ _ hσ.le _).trans (costEven_mono eP hi))

theorem costEven_mask (m : C(UnitTorus,ℝ)) (hm : ∀ x, m x ∈ Set.Icc (0:ℝ) 1) (u : UV) :
    costEven eP s κ (Screen.multiplication m u) ≤ costEven eP s κ u :=
  surfaceEven_mono eP (W_cts _ _ _) (fun x => W_nn x _ _ _) (fun x => W_mask m hm u x s κ)

theorem costEven_far (ht : 0 < t) (hn : 0 < N) (hM : 0 ≤ M) (m : C(UnitTorus,ℝ))
    (hm : ∀ x, m x ∈ Set.Icc (0:ℝ) 1) (u : UV) :
    costEven eP s κ (Screen.correction M t (Sync.heat ht hn) (Screen.multiplication m) u) ≤
      M/t*costEven eP s κ u := by
  have hc := div_nonneg hM ht.le
  let v := Sync.heat ht hn (Screen.multiplication m (Sync.heat ht hn u))
  have he (x : UnitTorus) :
      W x s κ (((M/t:ℝ):ℂ) • v) = M/t * W x s κ v := by
    rw [W,W,map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg hc]
  rw [Screen.correction,cropped_sym,ContinuousLinearMap.smul_apply]
  change costEven eP s κ (((M/t:ℝ):ℂ) • v) ≤ _
  rw [costEven]
  simp_rw [he]
  rw [surfaceEven_scale eP (W_cts s κ v) hc]
  exact mul_le_mul_of_nonneg_left ((costEven_cropped eP ht hn _).trans
    ((costEven_mask eP m hm _).trans (costEven_cropped eP ht hn _))) hc

theorem costEven_interval (r : Mesh q.setup N τ) (U : ℕ → UnitTorusL2)
    (hj : j ≤ r.k) (hh : i ≤ j) (ht : 0 < t) (hA : 0 ≤ A)
    (ha : ∀ l, i ≤ l → l < j → t ≤ r.t (l+1))
    (h : ∀ l, i ≤ l → l < j → costEven eP s κ (U (l+1) - U l) ≤ A/r.t (l+1)) :
    costEven eP s κ (U j-U i) ≤ feeFactor q*A/t := by
  let c := A/q.setup.g
  have hg := q.setup.ratio
  have hc : 0 ≤ c := by unfold c; positivity
  have h₁ (l : ℕ) (hl : i+1 ≤ l) (hl' : l < j) :
      costEven eP s κ (U l-U (i+1)) ≤ c/r.t (i+1) - c/r.t l := by
    induction hl with
    | refl => simp [costEven_zero]
    | @step l hi ih =>
      have hd : A/r.t (l+1) ≤ c/r.t l - c/r.t (l+1) := by
        rw [le_sub_iff_add_le,← add_div,div_le_div_iff₀ (r.pos _) (r.pos _),
          ← r.full _ (hl'.trans_le hj),
          show A+c = c*(1+q.setup.g) by
            rw [mul_add,mul_one,show c*q.setup.g = A from div_mul_cancel₀ _ hg.ne']
            ring, mul_assoc]
      have h₂ := (h l (Nat.le_of_succ_le hi) (Nat.lt_of_succ_lt hl')).trans hd
      exact (costEven_triangle eP s κ (U (l+1)) (U l) (U (i+1))).trans ((add_le_add h₂
        (ih (Nat.lt_of_succ_lt hl'))).trans_eq (by ring))
  rcases hh.eq_or_lt with he|hl
  · rw [he,sub_self,costEven_zero]
    have := feeFactor_pos q
    positivity
  have h₂ (l : ℕ) (hl : i ≤ l) (hl' : l < j) :
      costEven eP s κ (U (l+1)-U l) ≤ A/t :=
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
    refine (costEven_triangle eP s κ (U (j+1)) (U j) (U i)).trans ?_
    have ht' := (costEven_triangle eP s κ (U j) (U (i+1)) (U i)).trans
      (add_le_add hw (h₂ i le_rfl hl))
    exact (add_le_add (h₂ j (by omega) (by omega)) ht').trans_eq (by ring)


theorem costEven_remote (h : ∀ i, (a.pre i).ref.D = a.a.D) (p : Schedule W₀ a N M) (hj : j ≤ a.r.k)
    (hs : 0 < s) (u : UnitTorusDomain) :
    costEven eP s κ ((a.pre j).A z u - (a.pre (lastAt a.r j (s^2*N^2))).A z u) ≤
      leak q N * (costEven eP s κ u/s^2) := by
  have hn := p.pos
  have hM := q.setup.nonneg
  have hu := costEven_nn eP s κ u
  have he : leak q N * (costEven eP s κ u/s^2) =
      feeFactor q*(q.setup.M*costEven eP s κ u)/(s^2*N^2) := by unfold leak; ring
  rw [he]
  refine costEven_interval eP a.r (fun l => (a.pre l).A z u) hj (last_le _ _ _)
    (by positivity) (by positivity) (fun l hl hl' => (last_lt (Nat.lt_succ_of_le hl) hl').le) ?_
  intro l _ _
  rw [single h p]
  exact (costEven_far eP (a.r.pos _) hn hM _ ((sheet W₀ a N l).range z) _).trans_eq (by ring)


theorem costEven_neg (s κ : ℝ) (u : UV) : costEven eP s κ (-u) = costEven eP s κ u := by
  simp only [costEven,W,map_neg,norm_neg]

theorem costEven_sub (s κ : ℝ) (u v : UV) :
    costEven eP s κ (u-v) ≤ costEven eP s κ u + costEven eP s κ v := by
  rw [sub_eq_add_neg, ← costEven_neg eP s κ v]
  exact costEven_add eP s κ _ _

theorem costEven_split {u v t : UV} {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : ∀ x, W x s κ u ≤ p*W x s κ v + q*W x s κ t) :
    costEven eP s κ u ≤ p*costEven eP s κ v + q*costEven eP s κ t := by
  have hc := (continuous_const (y := p)).mul (W_cts s κ v)
  have hc' := (continuous_const (y := q)).mul (W_cts s κ t)
  have he := (surfaceEven_mono eP (hc.add hc') (fun x => W_nn x s κ u) h).trans (surfaceEven_add eP hc hc')
  rwa [surfaceEven_scale eP (W_cts s κ v) hp,surfaceEven_scale eP (W_cts s κ t) hq] at he

theorem excess_costEven (h : Channel a W₀ j w M hG)
    (hs : 0 < s) (v : UnitTorusDomain) :
    costEven eP s κ (excess a j s z v) ≤ leak q (ticks a) * (costEven eP s κ v / s^2) :=
  costEven_remote eP h.base h.plan h.bound hs v

theorem behind_costEven (h : Channel a W₀ j w M hG)
    (hs : 0 < s) (v : UnitTorusDomain) :
    costEven eP s κ (behind a j s z v) ≤
      costEven eP s κ ((a.pre j).A z v) + leak q (ticks a) * (costEven eP s κ v / s^2) := by
  refine le_trans ?_ (add_le_add le_rfl (excess_costEven eP (z:=z) h hs v))
  simpa only [excess,sub_sub_cancel] using costEven_sub eP s κ ((a.pre j).A z v) (excess a j s z v)

theorem costEven_recovered (o : Optic (Space Ω) β)
    (h : Channel a W₀ j w M hG) (hr : Small r)
    (h₀ : a.τ ≤ r^2) (h₁ : r^2 ≤ w^2) (v : UnitTorusDomain)
    (hl : (2/β)*leak q (ticks a) ≤ 1/2) :
    costEven eP r o.ξ v / r^2 ≤ 2*(6*o.C/β * (costEven eP r o.ξ (heat a.a (r^2/2) v) / r^2) +
      (2/β) * costEven eP r o.ξ ((a.pre j).A z v)) := by
  have hp := hr.pos
  have hβ := q.beta
  have hc := o.hc
  have hx := costEven_split eP (by positivity) (by positivity)
    (behind_solve (z:=z) o h hr h₀ h₁ v)
  have hb := behind_costEven eP (κ:=o.ξ) (z:=z) h hp v
  have he := hx.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ 2/β*r^2)))
  have ht := mul_le_mul_of_nonneg_right hl (costEven_nn eP r o.ξ v)
  rw [div_le_iff₀ (by positivity)]
  have heq : r^2*(costEven eP r o.ξ v / r^2) = costEven eP r o.ξ v :=
    mul_div_cancel₀ _ (by positivity)
  have heq' : r^2*(costEven eP r o.ξ (heat a.a (r^2/2) v) / r^2) =
      costEven eP r o.ξ (heat a.a (r^2/2) v) := mul_div_cancel₀ _ (by positivity)
  linarith only [he,ht,congrArg (fun x => (2/β*leak q (ticks a))*x) heq,
    congrArg (fun x => (6*o.C/β)*x) heq']

theorem costEven_shift (hs : Small s) (hr : Small r) (hl : s ≤ r) (hu : r^2 ≤ 3*s^2)
    (ht : 0 < ξ) (hk : 0 < κ) (he : 2*Real.pi*ξ ≤ 2*κ/3)
    (u : UV) :
    costEven eP s κ u/s^2 ≤ (3*Real.exp ξ)*(costEven eP r ξ u/r^2) := by
  have hp := hs.pos
  have hp' := hr.pos
  simp only [div_eq_inv_mul,←mul_assoc]
  rw [costEven,costEven,← surfaceEven_scale eP (W_cts s κ u) (by positivity : 0 ≤ (s^2)⁻¹),
    ← surfaceEven_scale eP (W_cts r ξ u) (by positivity : 0 ≤ 3*Real.exp ξ*(r^2)⁻¹)]
  refine surfaceEven_mono eP (continuous_const.mul (W_cts _ _ _))
    (fun x => mul_nonneg (by positivity) (W_nn x _ _ _)) (fun x => ?_)
  simpa only [div_eq_inv_mul,←mul_assoc] using scale_shift hs hr hl hu ht hk he x u
end Critical.Shield.Spatial.Quartic


