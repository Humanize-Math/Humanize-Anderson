import Critical.TransitCloudVelocity

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitCloudResponseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot
namespace Room
variable (h : s.Room w) {i : ℕ} (hj : j < s.grid.k) (hi : i < j)
    (z : ℕ → Ω) (x : UnitTorus)
local notation "t₀" => s.grid.t (j+1)
local notation "t₁" => s.grid.t (i+1)

def NearLayers (x : UnitTorus) (R : ℝ) (i j : ℕ) (I : Finset ℕ) : Prop :=
  ∀ l ∈ Finset.Ico i j, ∀ y, dist y x ≤ R+Real.sqrt (s.grid.t (l+1))/10 →
    h.mask l z y ≠ 0 → l ∈ I

def Response (C ε : ℝ) (n : ℕ) : Prop :=
  ∃ I : Finset ℕ, I.card ≤ n ∧ I ⊆ Finset.Ico i j ∧
  h.NearLayers z x (A^2*Real.sqrt t₀) i j I ∧
  ∀ (v : Input) (D : ℕ → UnitTorusOperator),
    D j-D i = ∑ l ∈ Finset.Ico i j, s.update l (h.maskRate l z v (D l)) →
    ∀ M, h.ActiveMajor z v D x (A^2*Real.sqrt t₀) i j M →
    ‖h.insertedVector hj z v (D j) x‖ ≤ h.pairedBudget hj (hi.trans hj) z v D C ε
      (∑ l ∈ I, priceAt s l * M l)

variable {R : ℝ} {M : ℕ → ℝ} {v : Input} {D : ℕ → UnitTorusOperator}

private theorem restricted {I : Finset ℕ} (hs : I ⊆ Finset.Ico i j)
    (ho : h.NearLayers z x R i j I) (hm : h.ActiveMajor z v D x R i j M) :
    ∃ B, h.ActiveMajor z v D x R i j B ∧
      payment s i j B = ∑ l ∈ I, priceAt s l * M l := by
  refine ⟨fun l => if l ∈ I then M l else 0,?_,?_⟩
  · intro l hl
    dsimp only
    constructor
    · split
      · exact (hm l hl).1
      · exact le_rfl
    intro y hy he
    rw [if_pos (ho l hl y hy he)]
    exact (hm l hl).2 y hy he
  · rw [payment]
    refine (Finset.sum_subset hs (f := fun l => priceAt s l * (if l ∈ I then M l else 0))
      (fun l _ hl => by simp only [if_neg hl,mul_zero])).symm.trans ?_
    exact Finset.sum_congr rfl fun l hl => by rw [if_pos hl]

include hj in
theorem near_layers {n k d : ℕ} (hk : j ≤ k) (ht : t₀ ≤ A^d*t₁)
    (he : Cloud.CompactPast s.grid (fun l => h.mask l z) k n d A) :
    ∃ I : Finset ℕ, I.card ≤ n ∧ I ⊆ Finset.Ico i j ∧
      h.NearLayers z x (A^2*Real.sqrt t₀) i j I := by
  obtain ⟨I,hI,hL⟩ := he j hk hj x
  refine ⟨I ∩ Finset.Ico i j,(Finset.card_le_card Finset.inter_subset_left).trans hI,
    Finset.inter_subset_right,?_⟩
  intro l hl y hy hne
  obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hl
  have hh := ht.trans (mul_le_mul_of_nonneg_left
    (s.grid.increasing (Nat.succ_le_succ h₁) (h₂.trans hj)) (pow_nonneg s.pos.le _))
  refine Finset.mem_inter.mpr ⟨hL l h₂ hh y ?_ hne,hl⟩
  rw [add_mul,one_mul]
  exact hy.trans (add_le_add le_rfl ((div_le_self (Real.sqrt_nonneg _) (by norm_num :
    (1:ℝ) ≤ 10)).trans (Real.sqrt_le_sqrt (s.grid.increasing (Nat.succ_le_succ h₂.le) hj))))

theorem response_test {n k d : ℕ} {C ε : ℝ} (he : 0 ≤ ε) (hk : j ≤ k) (ht : t₀ ≤ A^d*t₁)
    (hs : Cloud.CompactPast s.grid (fun l => h.mask l z) k n d A)
    (hv : h.Vacant z x (A^2*Real.sqrt t₀) (t₁/16) i j)
    (hp : ∀ a, Prefilter (div_pos (s.grid.pos (i+1)) (by norm_num : (0:ℝ) < 16))
        C 0 ((m.probes (Real.sqrt t₀)).p a x))
    (hr : ∀ a, Local.Ritz h.symbol (h.layer j z) t₀ ε (testing (A^2*Real.sqrt t₀) x)
        Set.univ ((m.probes (Real.sqrt t₀)).p a x)) :
    h.Response hj hi z x C ε n := by
  obtain ⟨I,hI,hi',ha⟩ := h.near_layers hj z x hk ht hs
  refine ⟨I,hI,hi',ha,?_⟩
  intro v D heq M hm
  obtain ⟨B,hB,hp'⟩ := h.restricted z x hi' ha hm
  rw [← hp']
  exact h.paired_test hj (hi.trans hj) z v D he x hi.le hv hp hr hB heq
end Room

theorem response_radius (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (d : Alarm.Family m) (B : ℝ) :
    ∃ C K c : ℝ, 0 ≤ C ∧ 0 < K ∧ 0 < c ∧ ∀ᶠ A in atTop,
    ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w) {j : ℕ} (hj : j < s.grid.k)
      {i : ℕ} (hi : i < j), A*s.grid.t (i+1) ≤ s.grid.t (j+1) →
    ∀ (z : ℕ → Ω) (x : UnitTorus), h.Vacant z x (A^2*Real.sqrt (s.grid.t (j+1)))
      (s.grid.t (i+1)/16) i j → ∀ {n k d : ℕ}, j ≤ k →
      s.grid.t (j+1) ≤ A^d*s.grid.t (i+1) →
      Cloud.CompactPast s.grid (fun l => h.mask l z) k n d A →
      h.Response hj hi z x C (K*Real.exp (-c*A^2)) n := by
  obtain ⟨γ,C,hγ,hC,hp⟩ := pulse_preimages d
  obtain ⟨_,K,c,_,hK,hc,hr⟩ := room_ritz W φ m d.profiles B
  refine ⟨C,K,c,hC,hK,hc,?_⟩
  filter_upwards [hr,meshes hp q.setup,eventually_ge_atTop γ⁻¹]
    with A ha hb hg s w h j hj i hi ht z x hv n k d' hjk hti he'
  have hp := s.grid.pos (j+1)
  have he : s.grid.t (i+1)/16 ≤ γ*Real.sqrt (s.grid.t (j+1))^2 := by
    rw [Real.sq_sqrt hp.le]
    refine (div_le_self (s.grid.pos _).le (by norm_num : (1:ℝ) ≤ 16)).trans ?_
    rw [← inv_mul_le_iff₀ hγ]
    exact (mul_le_mul_of_nonneg_right hg (s.grid.pos _).le).trans ht
  refine h.response_test hj hi z x (by positivity) hjk hti he' hv
    (fun a => hb s.grid j hj _ he a x) ?_
  intro a
  have hu := (ha h hj z x a).2 (A^2*Real.sqrt (s.grid.t (j+1)))
  rw [mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hp).ne'] at hu
  exact hu

end Gauge
end Critical.Shield.Method.Vary
