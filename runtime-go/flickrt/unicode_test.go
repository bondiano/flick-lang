package flickrt

import (
	"bufio"
	"os"
	"strings"
	"testing"
)

func fromCodePoints(field string) string { return runesString(parseRunes(field)) }

// The corpus is what Node's `normalize`, `toUpperCase` and `toLowerCase`
// give on strings of marks, Hangul, Greek sigma and compatibility forms,
// and their locale forms in Greek, Lithuanian, Turkish and Azeri.
func TestUnicodeIsJSs(t *testing.T) {
	f, err := os.Open("testdata/unicode.txt")
	if err != nil {
		t.Fatal(err)
	}
	defer f.Close()
	forms := []string{"NFC", "NFD", "NFKC", "NFKD"}
	scanner := bufio.NewScanner(f)
	for scanner.Scan() {
		if strings.HasPrefix(scanner.Text(), "#") {
			continue
		}
		fields := strings.Split(scanner.Text(), " | ")
		if len(fields) == 4 { // locale | input | upper | lower
			in := fromCodePoints(fields[1])
			if got, want := ToLocaleUpperCase(fields[0], in).(string), fromCodePoints(fields[2]); got != want {
				t.Errorf("%s upper %q = %q, JS gives %q", fields[0], in, got, want)
			}
			if got, want := ToLocaleLowerCase(fields[0], in).(string), fromCodePoints(fields[3]); got != want {
				t.Errorf("%s lower %q = %q, JS gives %q", fields[0], in, got, want)
			}
			continue
		}
		in := fromCodePoints(fields[0])
		for i, form := range forms {
			got := Normalize(NewData(form), in).(string)
			if want := fromCodePoints(fields[i+1]); got != want {
				t.Errorf("%s of %q = %q, JS gives %q", form, in, got, want)
			}
		}
		if got, want := ToUpperCase(in).(string), fromCodePoints(fields[5]); got != want {
			t.Errorf("upper %q = %q, JS gives %q", in, got, want)
		}
		if got, want := ToLowerCase(in).(string), fromCodePoints(fields[6]); got != want {
			t.Errorf("lower %q = %q, JS gives %q", in, got, want)
		}
	}
}

func TestCapitalizeFirstCodePoint(t *testing.T) {
	high := Slice(int32(0), int32(1), "\U00010428").(string)
	low := Slice(int32(1), int32(2), "\U00010428").(string)

	capCases := [][2]string{
		{"", ""},
		{"abc", "Abc"},
		{"élan", "Élan"},
		{"ßx", "SSx"},
		{"\U00010428x", "\U00010400x"},
		{high + "x", high + "x"},
		{high, high},
		{low + "x", low + "x"},
	}
	for _, tc := range capCases {
		if got := Capitalize(tc[0]).(string); got != tc[1] {
			t.Errorf("Capitalize(%q) = %q, want %q", tc[0], got, tc[1])
		}
	}

	uncapCases := [][2]string{
		{"", ""},
		{"ABC", "aBC"},
		{"Élan", "élan"},
		{"ΣΣ", "σΣ"},
		{"\U00010400X", "\U00010428X"},
		{high + "X", high + "X"},
		{high, high},
		{low + "X", low + "X"},
	}
	for _, tc := range uncapCases {
		if got := Uncapitalize(tc[0]).(string); got != tc[1] {
			t.Errorf("Uncapitalize(%q) = %q, want %q", tc[0], got, tc[1])
		}
	}
}
