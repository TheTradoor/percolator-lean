import Percolator.Core.Impl.Takeover

/-! # Margin credit at the admission boundary

The portfolio has paid its maintenance margin and needs two more units to meet initial margin.
Its booked gain is half of the source market's unpaid gains. Four units of collected losses
supply the missing two. With only three units of losses the share rounds down to one.
-/
namespace Percolator.Core.Proofs.MarginCreditExample

open LeanSVM.Verify.Query Percolator Percolator.Core.Impl

private def terms : Settle.Terms := ⟨1, 1000, 500, 0, 10000, true⟩
private def purse : TradeFill.Purse := ⟨0, 2, 2, 4, ⟨0, 0, 0, 0, true⟩⟩

private def trade (cash insurance : UInt64) : Scalar Unit := do
  let credit ← Settle.credit terms ⟨cash, insurance, 8, 0⟩ 4
  purse.check true credit

private def takeover (cash insurance : UInt64) : Scalar Unit := do
  let credit ← Settle.credit terms ⟨cash, insurance, 8, 0⟩ 4
  Takeover.canCarry purse credit

theorem trade_rejects_shortfall : (trade 3 5).eval = .error PErr.insufficientMargin := rfl
theorem takeover_rejects_shortfall : (takeover 3 5).eval = .error PErr.insufficientMargin := rfl
theorem trade_accepts_cash_share : (trade 4 0).eval = .ok () := rfl
theorem takeover_accepts_cash_share : (takeover 4 0).eval = .ok () := rfl

theorem inactive_credit_zero : (Settle.credit { terms with active := false } ⟨8, 0, 8, 0⟩ 4).eval = .ok 0 := rfl
theorem no_debt_credit_zero : (Settle.credit terms ⟨8, 0, 0, 0⟩ 0).eval = .ok 0 := rfl

/-- Insurance still funds an actual payout when it can cover the outstanding gains. -/
theorem insurance_pays_winner : (Settle.payGains true terms ⟨3, 5, 8, 0⟩ ⟨0, 0, 0, 4, 0, 0⟩).eval =
    .ok (⟨0, 4, 4, 1⟩, ⟨4, 0, 0, 0, 0, 0⟩) := rfl

end Percolator.Core.Proofs.MarginCreditExample
