import Critical.SamplingAverages
import Critical.TransitSeedFace

noncomputable section
namespace Critical.Shield.Method.Vary.Border
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open Critical.Collar
open scoped FixedMass NNReal InnerProductSpace
local instance transitBorderGridInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 740000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i ι : Cutoff)
  {β N n L B : ℝ} {q : Plan β}
  (m : Method q.setup) (r : Mesh q.setup N (micro L B ι))
  (c : ℝ) (hn : 0 < n)
  (j : ℕ) (t : Fin (r.tiles j).n) {p₀ : ℝ} (hp : p₀ ∈ Set.Icc (0:ℝ) 1)
  {G : KineticMatrix} (hG : matrixCube G (1/8))


/-- The mask mesh and the observed noise need not use the same cutoff.
Only the noise at i enters the Gaussian change of measure. -/
structure Facts (m : Method q.setup) (φ : UnitTorusMollifier)
    (N : ℝ) (i ι : Cutoff) (n L B : ℝ) : Prop where
  cutoff : i.ε ≤ ι.ε
  initial : micro L B ι*(L/i.ε^2 + B/i.ε^2) ≤ 1/8
  delay : micro L B i ≤ micro L B ι
  fits : Fits q.setup N n m.width.B
  good : q.setup.Good N n
  first : 2 ≤ n
  low : N ≤ 2*n
  high : n ≤ 2*N
  uniform : Uniform (4*q.R) uniformCost q.δ n
  rate : Rate 8 n q.δ (slide n) (coupling i.strength i.ε)
  price : ∀ t : ℝ, 0 < t → Collar.threshold uniformCost q.δ n t 8 ≤ q.A N t
  floor : Real.exp (-5*n) ≤ micro L B ι/2
  cap : slide n ≤ (B/2)/ratio L B
  period : 2*Real.pi ≤ n
  room : ∀ r : Mesh q.setup N (micro L B ι), ∀ j ≤ r.k,
    enlarge (m.separation φ L B)*n*Real.sqrt (r.t j) ≤ 1


private theorem epsilon (i : Cutoff) : i.ε = Real.exp (-i.length) := by
  rw [Real.exp_neg,show Real.exp i.length = 1/i.ε from Real.exp_log (one_div_pos.mpr i.positive),
    one_div,inv_inv]

theorem facts (hl : 0 ≤ L) (hb : 0 < B) (ha : 83 ≤ q.p) :
    ∀ᶠ N in atTop, ∀ i ι : Cutoff, i.length = N → N = (⌊ι.length⌋₊:ℝ)+1 →
      Record.Corridor i.length i →
      Fits q.setup N ⌊ι.length⌋₊ m.width.B →
      q.setup.Good N ⌊ι.length⌋₊ →
      Facts m φ N i ι ⌊ι.length⌋₊ L B := by
  obtain ⟨D,hd⟩ := eventually_atTop.mp (eventually_uniform (4*q.R) uniformCost q.δ
    q.pos (by unfold uniformCost; positivity))
  have he := enlarge_ge (m.separation_pos φ L B)
  have hc := ratio_pos hl hb
  filter_upwards [eventually_ge_atTop (D+1),
    eventually_ge_atTop (16*(L+B+1)+3),eventually_ge_atTop (2*Real.pi+1),
    eventually_ge_atTop (4*Real.pi^2+1),eventually_ge_atTop ((q.δ/8)⁻¹+1),
    eventually_ge_atTop (((B/2)/ratio L B)⁻¹+1),
    threshold_le q 8 (by norm_num; exact ha),
    tail_room q.setup _ (zero_lt_one.trans_le he)] with N hD h₁ h₂ h₃ h₄ h₅ hp hr

  intro i ι hi hh h hf hg
  let n : ℝ := ⌊ι.length⌋₊
  have hn : 2 ≤ n := by linarith only [h₁,hl,hb,hh]
  have hn' : 1 ≤ n := by linarith only [hn]
  have hn₀ := zero_lt_one.trans_le hn'
  have hn₂ : n ≤ i.length := by linarith only [hh,hi]
  have hn₃ : n ≤ 2*N := by linarith only [hh,hn]
  have he : ι.length ≤ i.length := (Nat.lt_floor_add_one ι.length).le.trans_eq
    (hh.symm.trans hi.symm)
  have he' : i.ε ≤ ι.ε := by
    rw [epsilon i,epsilon ι]
    exact Real.exp_le_exp.mpr (neg_le_neg he)
  have hd' : micro L B i ≤ micro L B ι := by
    unfold micro
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
      (by linarith only [Nat.cast_le (α := ℝ) |>.mpr (Nat.floor_mono he)])) (by positivity)
  have hx := coupling_bounds i h (by linarith only [h₃,hh] : 4*Real.pi^2 ≤ n) hn₂
    (by linarith only [hi,hh,hn])
  refine ⟨he',?_,hd',hf,hg,hn,by linarith only [hh,hn],hn₃,
    hd n (by linarith only [hD,hh]),rate hn' q.pos hx (slide_pos hn₀)
      (slide_small (div_pos q.pos (by norm_num)) hn' (by linarith only [h₄,hh]))
      (slide_small zero_lt_one hn' (by simpa only [inv_one] using hn')) ?_,
    fun _ ht => hp hn₀ hn₃ ht,micro_floor hl hb (by linarith only [h₁,hh]) rfl,
    slide_small (by positivity) hn' (by linarith only [h₅,hh]),
    by linarith only [h₂,hh],fun r => hr r hn₀.le hn₃⟩
  · have heq : micro L B ι = i.ε^2/(8*(L+B+1)) := by
      rw [micro,epsilon i,hi,hh,sq,← Real.exp_add]
      congr 2
      ring
    rw [heq,← add_div]
    have hi' := i.positive
    rw [div_mul_div_comm,div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [sq_nonneg i.ε]
  rw [slide,inv_inv]

end Critical.Shield.Method.Vary.Border
