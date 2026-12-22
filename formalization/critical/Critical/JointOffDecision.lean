import Critical.JointOffAmounts

/-! Uniform exponential locality of the actual amplitudes, including
the decision made at a shortened terminal interval. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 690000

variable {β N τ n : ℝ} {s : Seed.Setup β} {i : Cutoff} {m : Method s}
  {r : Seed.Mesh s N τ} {B c : ℝ} {d : Kinetic} {a : RealAxis.HeatSymbol}
  {hn : 0 < n} {j : ℕ} {K δ C b L D : ℝ}

def cost (m : Method s) (C K δ L : ℝ) :=
  max 1 (max (m.switchCost L*C) (m.switchCost L*(fee K δ*s.M)))

def truncated (i : Cutoff) (m : Method s) (r : Seed.Mesh s N τ) (B c : ℝ) (d : Kinetic)
    (a : RealAxis.HeatSymbol) (hn : 0 < n) (j k : ℕ) (R : ℝ) :=
  if k ≤ j then osc i m r B c d a hn j k R else 0

theorem positive (i : Cutoff) (m : Method s) (r : Seed.Mesh s N τ) (B c : ℝ) (d : Kinetic)
    (a : RealAxis.HeatSymbol) (hn : 0 < n) (j k : ℕ) (R : ℝ) :
    0 ≤ truncated i m r B c d a hn j k R := by
  unfold truncated
  split
  · exact osc_nonneg _ _ _ _ _ _ _ _ _ _ _
  exact le_rfl

theorem recurrence (h : m.Trials i r B c d a hn j δ K C b)
    (hd : 0 < δ) (hC : 0 < C) (hL : 0 < L) (hs : Switch L) (hj : j < r.k)
    (hD : 4 < D) :
    Recursion (radius r) r.k (1-2/D) (cost m C K δ L) (b/D) (D * max 3 m.width.B)
      (truncated i m r B c d a hn j) := by
  let A := cost m C K δ L
  have ha : 1 ≤ A := le_max_left _ _
  have ha₀ := zero_le_one.trans ha
  have h₁ : m.switchCost L*C ≤ A := le_trans (le_max_left _ _) (le_max_right _ _)
  have h₂ : m.switchCost L*(fee K δ*s.M) ≤ A :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  constructor
  · intro k _ R _
    unfold truncated
    split
    · exact (osc_unit _ _ _ _ _ _ _ _ _ _ _).trans ha
    exact ha₀
  intro k _ R hr
  let F := truncated i m r B c d a hn j
  let V := ∑ l ∈ Finset.range k, (radius r k/radius r l)^2*F l ((1-2/D)*R)
  have hv : 0 ≤ V := Finset.sum_nonneg fun l _ =>
    mul_nonneg (sq_nonneg _) (positive _ _ _ _ _ _ _ _ _ _ _)
  let E := Real.exp (-(b/D*(R/radius r k)))
  have he : 0 ≤ E := (Real.exp_pos _).le
  change truncated i m r B c d a hn j k R ≤ A*E + A*V
  rw [truncated]
  split
  next hk =>
    apply csSup_le ⟨0,zero_mem _ _ _ _ _ _ _ _ _ _ _⟩
    rintro z ⟨x,u,v,hx,rfl⟩
    have hh := compare_osc h hd hC hL hs hj hD hk hx hr
    have heq : (∑ l ∈ Finset.range k, (radius r k/radius r l)^2*
        osc i m r B c d a hn j l ((1-2/D)*R)) = V := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [show F l ((1-2/D)*R) = _ from if_pos ((Finset.mem_range.mp hl).le.trans hk)]
    dsimp only at hh
    rw [heq] at hh
    refine hh.trans ?_
    change m.switchCost L * (C*E+fee K δ*(s.M*V)) ≤ A*E + A*V
    linarith only [mul_le_mul_of_nonneg_right h₁ he,mul_le_mul_of_nonneg_right h₂ hv]
  exact add_nonneg (mul_nonneg ha₀ he) (mul_nonneg ha₀ hv)

theorem decisions (m : Method s) (K : ℝ) (hd : 0 < δ) (hC : 0 < C) (hb : 0 < b) :
    ∃ B₀ c₀ : ℝ, 0 < B₀ ∧ 0 < c₀ ∧ ∀ {N τ n : ℝ} (i : Cutoff) (r : Seed.Mesh s N τ)
      (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ),
      j < r.k → m.Trials i r B c d a hn j δ K C b →
      ∀ k ≤ j, ∀ {u v : Tape j} {x : UnitTorus} {R : ℝ}, 0 ≤ R → matchOn j u v x R →
      |m.amount i r B c d a hn j k u x - m.amount i r B c d a hn j k v x| ≤
        B₀*Real.exp (-(c₀*(R/radius r k))) := by
  obtain ⟨D,hD,_,hθ⟩ := choose_collar s
  obtain ⟨L,hL,hs⟩ := switch_exists
  have hD₀ : 0 < D := by linarith
  have hd' : 0 ≤ D*max 3 m.width.B := mul_nonneg hD₀.le
    (le_trans (by norm_num : (0:ℝ) ≤ 3) (le_max_left _ _))
  have hc : 0 < cost m C K δ L := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨B₀,hB₀,he⟩ := physical s (div_pos hb hD₀) hc hd' hθ
  refine ⟨B₀,b/D/2,hB₀,by positivity,?_⟩
  intro N τ n i r B c d a hn j hj h k hk u v x R hR hx
  have ht := he r (positive i m r B c d a hn j) (recurrence h hd hC hL hs hj hD)
    k (hk.trans_lt hj) R hR
  rw [truncated,if_pos hk] at ht
  exact (osc_bound i m r B c d a hn k hx).trans ht

end Critical.Shield.Alarm.OffBall.Collar
