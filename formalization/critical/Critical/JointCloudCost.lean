import Critical.JointNeighborhood

/-! Charge all observation cells at the largest scale and all
polynomially many choices of the fixed-length list. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Alarm
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000
set_option synthInstance.maxHeartbeats 95000

variable {β N τ H : ℝ} {s : Setup β}

theorem Cloud.cost (s : Setup β) (hH : 0 ≤ H) (J d : ℕ) :
    ∀ᶠ N in atTop, ∀ {τ : ℝ} (b : Mesh s N τ) (L : ℝ), N ≤ L →
      (b.k:ℝ)*(Real.exp (5*L)*(((b.k:ℝ)*(2*L^d+1)^4)^J*Real.exp (-(H+9)*L))) ≤
        Real.exp (-H*N) := by
  let C := |s.loss.K|
  let A := C*(C*3^4)^J
  let p := 1+(1+d*4)*J
  have hp := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑p)
    4 (by norm_num)).const_mul A
  rw [mul_zero] at hp
  obtain ⟨T,ht⟩ := eventually_atTop.mp (hp.eventually (gt_mem_nhds zero_lt_one))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (1:ℝ)] with N hN h₁
  intro τ b L hL
  have hl := h₁.trans hL
  have hpos := zero_lt_one.trans_le hl
  have hc : 0 ≤ C := abs_nonneg _
  have hb : (b.k:ℝ) ≤ C*L :=
    b.count.trans (mul_le_mul (le_abs_self _) hL (zero_le_one.trans h₁) hc)
  have he := (ht L (hN.trans hL)).le
  rw [Real.rpow_natCast] at he
  have h₀ : 2*L^d+1 ≤ 3*L^d := by linarith only [one_le_pow₀ (n := d) hl]
  have h₂ : (b.k:ℝ)*((b.k:ℝ)*(2*L^d+1)^4)^J ≤ A*L^p := by
    refine (mul_le_mul hb (pow_le_pow_left₀ (by positivity)
      (mul_le_mul hb (pow_le_pow_left₀ (by positivity) h₀ 4)
        (by positivity) (by positivity)) J) (by positivity) (by positivity)).trans_eq ?_
    unfold A p
    rw [pow_add,pow_mul,pow_add,pow_mul]
    ring
  calc
    _ = ((b.k:ℝ)*((b.k:ℝ)*(2*L^d+1)^4)^J)*Real.exp (-4*L)*Real.exp (-H*L) := by
      rw [mul_assoc _ (Real.exp (-4*L)),← Real.exp_add,show -4*L+-H*L = 5*L+(-(H+9)*L) by ring,Real.exp_add]
      ring
    _ ≤ Real.exp (-H*L) := mul_le_of_le_one_left (Real.exp_pos _).le
      ((mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le).trans (by rwa [mul_assoc]))
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hL (neg_nonpos.mpr hH))

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {L B γ κ : ℝ} {q : Plan β}
  (m : Method q.setup)

theorem cloud_rare (prof : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B) (hH : 0 ≤ H)
    (hκ : 0 < κ) (hγ : 0 < γ) :
    ∃ J : ℕ, 0 < J ∧ ∀ f : ℕ, ∀ᶠ N : ℝ in atTop,
    ∀ {i : Cutoff} {c x : ℝ} {G : KineticMatrix} (hG : matrixCube G (1/8))
      (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh q.setup N (micro L B i)),
      let p := physical W φ m L B N i c x hG hn r
      p.Origin W φ L B →
      (∀ j < r.k, p.trusted (supply P) j) →
      m.SmallInput W φ i r hn hG c κ γ (H+10) →
      (supply P).real {z | ¬ m.cloud r
        (m.masksAt W φ i r (matrixKinetic G hG) (matrixHeat G hG) hn c z)
        ⌊i.length⌋₊ (spread i J f) J} ≤ Real.exp (-H*N) := by
  obtain ⟨J,hJ,h⟩ := m.list_price W φ prof hl hb H hκ hγ
  refine ⟨J,hJ,fun f => ?_⟩
  let d := cloudPower J f
  filter_upwards [h,Cloud.cost q.setup hH J d,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop ((2*(J:ℝ)+1)*(m.C+2)+3)] with N hN hc h₁ h₂
  intro i c x G hG hn r p hp ht hs
  have hi : N ≤ i.length := hp.start.low
  have hL := i.length_pos
  have hcount (j) (hj : j < r.k) : ((r.tiles j).n:ℝ) ≤ Real.exp (5*i.length) :=
    cell_count r j hj hl hb hi (zero_le_one.trans h₁) hp.start.offset q.setup.short
  let Y := m.active W φ i r B c (matrixKinetic G hG) (matrixHeat G hG) hn
  have he := Cloud.scattering r Y J (by positivity : 0 < i.length^d)
    (Real.exp_pos (-(H+9)*i.length)).le hcount (hN hG hn r hp ht hs)
  refine (measureReal_mono ?_).trans (he.trans (hc r i.length hi))
  intro z hz hsc
  exact hz (m.cloud_of_scattered i r _ (Y := Y) (z := z) (f := f) (Nat.floor_le hL.le) (h₁.trans hi)
    (h₂.trans hi) (fun j y hy => ⟨y,rfl,hy⟩) hsc)

end Critical.Shield.Method

