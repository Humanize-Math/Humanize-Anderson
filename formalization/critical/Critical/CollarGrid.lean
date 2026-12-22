import Critical.CollarSize
import Critical.CollarRate
import Critical.CollarMargin
import Critical.LocalRank

/-! Simultaneous estimates on the whole scale mesh. The displacement
is exactly n⁻⁸, and one additional power in the final polynomial
absorbs all constants independent of the strip. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
open Seed Shield

def slide (n : ℝ) := (n^8)⁻¹

theorem slide_small {c n : ℝ} (hc : 0 < c) (hn : 1 ≤ n) (hu : c⁻¹ ≤ n) :
    slide n ≤ c := by
  have := zero_lt_one.trans_le hn
  unfold slide
  apply (inv_le_comm₀ (by positivity) hc).mpr
  exact hu.trans (le_self_pow₀ hn (by decide))

theorem slide_pos {n : ℝ} (hn : 0 < n) : 0 < slide n := by unfold slide; positivity

variable {β : ℝ} (q : Plan β) (m : Method q.setup) (φ : UnitTorusMollifier)
  {L B : ℝ}

structure Grid (N : ℝ) (i : Cutoff) (n : ℝ) (L B : ℝ) : Prop where
  fits : Fits q.setup N n m.width.B
  good : q.setup.Good N n
  first : 2 ≤ n
  low : N ≤ 2*n
  high : n ≤ 2*N
  uniform : Uniform (4*q.R) uniformCost q.δ n
  rate : Rate 8 n q.δ (slide n) (coupling i.strength i.ε)
  price : ∀ t : ℝ, 0 < t → Collar.threshold uniformCost q.δ n t 8 ≤ q.A N t
  floor : Real.exp (-5*n) ≤ micro L B i/2
  cap : slide n ≤ (B/2)/ratio L B
  period : 2*Real.pi ≤ n
  room : ∀ r : Mesh q.setup N (micro L B i), ∀ j ≤ r.k,
    enlarge (m.separation φ L B)*n*Real.sqrt (r.t j) ≤ 1

theorem grid (hl : 0 ≤ L) (hb : 0 < B) (ha : 83 ≤ q.p) :
    ∀ᶠ N in atTop, ∀ i : Cutoff, N ≤ i.length → i.length ≤ 2*N →
      Record.Corridor i.length i → Grid q m φ N i ⌊i.length⌋₊ L B := by
  obtain ⟨T,ht⟩ := q.setup.good
  obtain ⟨D,hd⟩ := eventually_atTop.mp (eventually_uniform (4*q.R) uniformCost q.δ
    q.pos (by unfold uniformCost; positivity))
  have he := enlarge_ge (m.separation_pos φ L B)
  have hc := ratio_pos hl hb
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (D+1),
    eventually_ge_atTop (16*(L+B+1)+3),eventually_ge_atTop (2*Real.pi+1),
    eventually_ge_atTop (4*Real.pi^2+1),eventually_ge_atTop ((q.δ/8)⁻¹+1),
    eventually_ge_atTop (((B/2)/ratio L B)⁻¹+1),
    Shield.fits q.setup m.width.B,threshold_le q 8 (by norm_num; exact ha),
    tail_room q.setup _ (zero_lt_one.trans_le he)] with N hT hD h₁ h₂ h₃ h₄ h₅ hf hp hr
  intro i hi hu h
  let n : ℝ := ⌊i.length⌋₊
  have hh : i.length < n+1 := Nat.lt_floor_add_one _
  have hn : 2 ≤ n := by linarith only [h₁,hl,hb,hh,hi]
  have hn' : 1 ≤ n := by linarith only [hn]
  have hn₀ := zero_lt_one.trans_le hn'
  have hn₂ : n ≤ i.length := Nat.floor_le i.length_pos.le
  have hn₃ := hn₂.trans hu
  have hg := coupling_bounds i h (by linarith only [h₃,hi,hh]) hn₂
    (by linarith only [hh,hn])
  refine ⟨hf i hi,ht N hT i hi,hn,by linarith only [hi,hh,hn],hn₃,
    hd n (by linarith only [hD,hi,hh]),rate hn' q.pos hg (slide_pos hn₀)
      (slide_small (div_pos q.pos (by norm_num)) hn' (by linarith only [h₄,hi,hh]))
      (slide_small zero_lt_one hn' (by simpa only [inv_one] using hn')) ?_,
    fun _ ht => hp hn₀ hn₃ ht,micro_floor hl hb (by linarith only [h₁,hi,hh]) rfl,
    slide_small (by positivity) hn' (by linarith only [h₅,hi,hh]),
    by linarith only [h₂,hh,hi],fun r => hr r hn₀.le hn₃⟩
  rw [slide,inv_inv]

end Critical.Collar
