import Critical.LocalRank
import Critical.SeedLocal
import Critical.LocalTest

/-! Payment of failed anchors. A single uniform rank threshold controls
the crude cost on the entire parameter space. The same threshold works
for every length of the finite tape. -/

noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 730000

namespace Parametrization
variable {Z : Type} [MeasurableSpace Z] {ρ : Measure Z} (p : Parametrization ρ)

local instance : MeasurableSpace p.X := p.space

def affordable (N : ℝ) : Prop :=
  p.h ≤ 1 ∧ 100*N ≤ p.L ∧ p.ν.real p.bad ≤ Real.exp (-100*N)

theorem pay {N t n : ℝ} (hN : 1 ≤ N) (hn : 0 ≤ n) (hu : n ≤ 2*N)
    (ht : Real.exp (-6*N) ≤ t) (h : p.affordable N) :
    p.paid (n^24*2 + 1) (t^2*Real.exp (-N)) := by
  obtain ⟨hh,hL,hb⟩ := h
  have he : n^24 ≤ Real.exp (48*N) := by
    refine (pow_le_pow_left₀ hn (hu.trans ((le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp (2*N)))) 24).trans_eq ?_
    rw [← Real.exp_nat_mul]
    norm_num
    ring_nf
  have h₀ : 1 ≤ Real.exp (48*N) := by linarith only [hN,Real.add_one_le_exp (48*N)]
  have hm : n^24*2 + 1 ≤ 3*Real.exp (48*N) := by linarith only [he,h₀]
  have h₁ : Real.exp (-p.L) ≤ Real.exp (-100*N) :=
    Real.exp_le_exp.mpr (by linarith only [hL])
  have hg : 9 ≤ Real.exp (39*N) := by linarith only [hN,Real.add_one_le_exp (39*N)]
  unfold paid
  calc
    _ ≤ 2*(3*Real.exp (48*N))*Real.exp (-100*N) +
          3*Real.exp (48*N)*Real.exp (-100*N) := by
      exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hm (by norm_num)) hb
        measureReal_nonneg (by positivity))
        (mul_le_mul ((mul_le_of_le_one_left (by positivity) hh).trans hm) h₁
          (Real.exp_pos _).le (by positivity))
    _ = 9*(Real.exp (48*N)*Real.exp (-100*N)) := by ring
    _ ≤ Real.exp (39*N)*(Real.exp (48*N)*Real.exp (-100*N)) :=
      mul_le_mul_of_nonneg_right hg (by positivity)
    _ = Real.exp (-6*N)^2*Real.exp (-N) := by
      rw [sq,← Real.exp_add,← Real.exp_add,← Real.exp_add,← Real.exp_add]
      congr 1
      ring
    _ ≤ t^2*Real.exp (-N) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le ht _) (Real.exp_pos _).le

end Parametrization

namespace Method
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)

def GoodSites (E : Fin (r.tiles j).n → Set UnitTorus) (A δ : ℝ) : Prop :=
  ∀ p₀ ∈ Set.Icc (0:ℝ) 1, ∀ t : Fin (r.tiles j).n,
    ∃ p : Parametrization (m.pairLaw W φ i r j t n p₀),
      p.affordable N ∧
      p.successful (m.jumpCost i r B c d a hn j t) (m.spectralCost i r B c d a hn j t (E t) A δ)

theorem local_jump {L B : ℝ} (hl : 0 ≤ L) (hb : 0 < B) :
    ∀ᶠ N : ℝ in atTop, ∀ i : Cutoff, N ≤ i.length →
      ∀ (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh s N (micro L B i)) (j : ℕ), j < r.k →
      ∀ (c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (t : Fin (r.tiles j).n) z,
      m.jumpCost i r B c d a hn j t z ∈ Set.Icc (0:ℝ) ((⌊i.length⌋₊:ℝ)^24*2+1) := by
  filter_upwards [Cube.uniform_grid_rank s hl hb 0] with N h i hi hn r j hj c d a t z
  let p := (m.replay r a j ⌊i.length⌋₊).paint r hn (base i B c d j)
  let l := m.staged i r B c d a hn j j
  obtain ⟨q⟩ := h i hi hn r j hj p (base i B c d j) z.1 t z.2.1
  have he : ‖Cube.jump l z.1 t z.2.1‖ ≤ 2 := by
    unfold Cube.jump
    exact (norm_sub_le _ _).trans ((add_le_add
      ((l.sample _).damped_norm _) ((l.sample _).damped_norm _)).trans_eq (by norm_num))
  exact ⟨(m.jumpCost_bound i r B c d a hn j t z).1,q.bound.trans
    (add_le_add (mul_le_mul_of_nonneg_left he (by positivity)) (by simp))⟩

/-- A common asymptotic threshold valid simultaneously for all layer
indices, all Bernoulli parameters and all cells. -/
theorem good_local {L B : ℝ} (hl : 0 ≤ L) (hb : 0 < B) :
    ∀ᶠ N : ℝ in atTop, ∀ i : Cutoff, N ≤ i.length → i.length ≤ 2*N →
      s.potential/micro L B i ≤ Real.exp (6*N) →
      ∀ (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh s N (micro L B i)) (j : ℕ), j < r.k →
      ∀ (c : ℝ) (d : Kinetic) {G : KineticMatrix} (hG : matrixCube G (1/8)),
      |c-1| ≤ L/i.ε^2 → d.D = (matrixKinetic G hG).D → Seed.Principal d →
      ∀ {R A : ℝ}, 0 < R → 0 ≤ A →
      m.GoodSites W φ i r B c d (matrixHeat G hG) hn j ((r.tiles j).region R) A s.δ →
      Seed.Local (supply P) (m.live W φ i r B c d (matrixHeat G hG) hn j)
        (m.cellsAt W φ i r B c d (matrixHeat G hG) hn j) ((r.tiles j).region R) A s.δ
        ((r.t (j+1))^2*Real.exp (-N)) := by
  obtain ⟨T,ht⟩ := s.good
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (8*(L+B+1)+2),
    fits s m.width.B,m.local_jump hl hb]
    with N hT hN hfit hjump i h₁ h₂ hv hn r j hj c d G hG hm hg hp R A hr ha h
  have hN' : 1 ≤ N := by linarith only [hN,hl,hb]
  have hn' : 1 ≤ (⌊i.length⌋₊:ℝ) := by
    have hn' : 0 < ⌊i.length⌋₊ := by exact_mod_cast hn
    exact_mod_cast Nat.succ_le_of_lt hn'
  have he := micro_bottom hl hb hN h₂
  let e := (r.tiles j).expanded (r.pos (j+1)) (r.unit (j+1) hj) hr
  refine m.priced_local W φ i r B c d hn j A hG (hfit i h₁) hg hp (ht N hT i h₁)
    (base_clipped i B c d j hl hb hm) he hv hn' hj e ha (hjump i h₁ hn r j hj c d _) ?_
  intro p₀ ht' t
  obtain ⟨p,hp',h₀⟩ := h p₀ ht' t
  exact ⟨p,p.pay hN' hn.le ((Nat.floor_le i.length_pos.le).trans h₂)
    (he.trans (r.first _ hj)) hp',h₀⟩

end Method
end Critical.Shield
