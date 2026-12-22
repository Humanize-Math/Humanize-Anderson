import Critical.TransitEndSurvey

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Collar
open scoped FixedMass ComplexConjugate InnerProductSpace Topology ContinuousMap
local instance transitEndLayerInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
local notation "ν₀" => (volume : Measure UnitTorus)


open Alarm

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {q : Seed.Plan β} (m : Method q.setup) {N L B c x : ℝ}
  (i : Cutoff) (r : Mesh q.setup N (micro L B i))
  (hn : 0 < (⌊i.length⌋₊:ℝ)) {G : KineticMatrix} (hG : matrixCube G (1/8))


variable {K v C D : ℝ} {J p p' k : ℕ}

structure EndReady (J p p' : ℕ) (K C D x : ℝ) : Prop where
  width : Rings.Wide q.setup J p K N
  terminal : Rings.EndWidth q.setup (J+1) p' K N
  prices : m.EndPrices J (topFee C D (5*q.setup.δ) N (packingPower (J+1) p')) N
  cle : 0 ≤ C
  dle : 0 ≤ D
  maximal : EndMaximal q C D
  comp : m.Compressed W φ (2*J) N
  norms : Collar.normalized m
  fit : Fits q.setup N ⌊i.length⌋₊ m.width.B
  good : q.setup.Good N ⌊i.length⌋₊
  principal : Principal (matrixKinetic G hG)
  near : matrixCube G ((10*q.setup.δ)/256)
  budget : (r.k:ℝ)*Decay.fee q.setup.M ⌊i.length⌋₊ ≤ 1
  short : r.t r.k ≤ 1
  period : 2*Real.pi*Real.sqrt (r.t r.k) ≤ 1
  size : m.width.B ≤ m.C*(⌊i.length⌋₊:ℝ)
  mixed : m.mixedCost switch_exists.choose*(1+r.k*q.M) ≤ N^2
  first : 0 ≤ L
  bound : 0 < B
  min : 2 ≤ N
  floor : 2 ≤ (⌊i.length⌋₊:ℝ)
  low : N ≤ i.length
  high : i.length ≤ 2*N
  start : 1 + Real.log (8*(L+B+1))/2 ≤ β*N/20
  margin : |x| ≤ 2*β/1000
  scale : 4 ≤ β*N

structure EndReading (J p p' : ℕ) (K x c : ℝ) : Prop where
  bound : |c-1| ≤ L/i.ε^2
  origin : (physical W φ m L B N i c x hG hn r).Origin W φ L B
  number : Numbers W φ m L B N i c x hG
  reliable : m.ReliableEnd W φ i r hn hG c K J p p'

variable {W φ m i r hn hG}


theorem EndReady.bill (h : m.EndReady W φ i r hG J p p' K C D x)
    (hc : m.EndReading W φ i r hn hG J p p' K x c)
    (hv : m.EndReading W φ i r hn hG J p p' K x v)
    (he : v ≠ c) (hk : k < r.k) :
    let a := m.masksAt W φ i r (matrixKinetic G hG) (matrixHeat G hG) hn
    let f (c : ℝ) := (physical W φ m L B N i c x hG hn r).plainVector
    EndBill (supply P) (endPair q.setup.M (r.t (k+1)) (smoothAt r hn k)
      (a v) (a c) k (f c) (f v)) ((r.t r.k)^2*(1/N^3)*|v-c|) := by
  intro a f
  have hn' : 1 ≤ N := by linarith only [h.min]
  have hN := zero_lt_one.trans_le hn'
  have hu := switch_exists.choose_spec
  have hs := terminal_sample W φ m i r hn hG h.floor h.budget (Nat.zero_le k |>.trans_lt hk)
    h.near hc.origin
  have hs' := terminal_sample W φ m i r hn hG h.floor h.budget (Nat.zero_le k |>.trans_lt hk)
    h.near hv.origin
  rcases le_total ((i.length ^ packingPower (J+1) p') ^ 2 * r.t (k+1)) (r.t r.k) with hl|hl
  · have hg := m.decision_uniform W φ i r (matrixKinetic G hG) hn hG
      h.first h.bound h.fit rfl h.principal h.good h.norms hc.bound hv.bound hu.1.le hu.2
      h.high h.start hn' k hk
    have hz := (measureReal_union_le _ _).trans
      ((add_le_add hc.reliable hv.reliable).trans_eq (add_halves _))
    refine h.prices.early hN (r.pos _) (abs_nonneg _) (smoothAt_contract i r hn k)
      (fun z => (hs z).norm) (fun z => (hs' z).norm) hg hz ?_
    intro z hE
    have h₁ : m.CountedEnd W φ i r hn hG c K J p p' z :=
      Classical.byContradiction fun H => hE (Or.inl H)
    have h₂ : m.CountedEnd W φ i r hn hG v K J p p' z :=
      Classical.byContradiction fun H => hE (Or.inr H)
    have h₃ := m.counted_cluster W φ i r hn hG h.norms h.width h.comp h.first h.bound h.min
      hc.bound hv.bound h.principal hc.origin hv.origin h₁.1 h₂.1
    exact ⟨m.mixed_bound W φ i r (matrixKinetic G hG) hn hG h.size h.first h.bound h.fit
        rfl h.principal h.good h.norms hc.bound hv.bound h.min h.mixed h₃ k hk,
      TerminalSample.sparse W φ i r hn hG (a v z) (a c z) (hs z) h.terminal h.low hk h₂.2 h₁.2 hl,
      TerminalSample.sparse W φ i r hn hG (a v z) (a c z) (hs' z) h.terminal h.low hk h₂.2 h₁.2 hl⟩
  have hr := m.counted_rows W φ i r hn hG h.norms h.width h.comp h.first h.bound h.min
    hc.bound hv.bound h.principal hc.origin hv.origin h.fit h.good h.size h.mixed le_rfl
    hc.reliable.typical hv.reliable.typical
  have ha : 0 ≤ Ladder.price (2*J) := Nat.cast_nonneg _
  have hx := m.energy_of_rows W φ i r hn hG h.first h.bound h.high h.start h.margin ha hn'
    le_rfl h.scale h.fit h.principal h.good h.norms hc.bound hv.bound hc.number hv.number hr k hk
  have hd : 0 < 5*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  exact h.prices.late hN (r.pos _) (r.pos _) (abs_pos.mpr (sub_ne_zero.mpr he))
    (topFee_pos h.cle h.dle hd _ _) hx.1 hx.2
    (fun z => TerminalSample.top W φ i r hn hG _ (hs z) h.cle h.dle h.maximal h.floor
      h.high h.short h.period hk hl)
    (fun z => TerminalSample.top W φ i r hn hG _ (hs' z) h.cle h.dle h.maximal h.floor
      h.high h.short h.period hk hl)
    (Reset.heat_fourth_int (r.pos (k+1)) hn (end_short i r k hk h.short h.floor))

end Critical.Shield.Method

